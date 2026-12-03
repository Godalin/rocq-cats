open Names
open Constrexpr

type parameter = {
  name : Id.t;
  binder : local_binder_expr;
}

type selected_key = { spelling : Id.t; projection : GlobRef.t }
let same_selected_key x y = Component_keys.same_key x.projection y.projection

type role =
  | Mixin of selected_key option
  | Value

type selection = Witness of GlobRef.t | Ordinary

type dependency = {
  key : selected_key option;
  binder_key : selected_key option;
  selection : selection;
  arguments : constr_expr list;
  instance : instance_expr option;
  parameter : parameter;
  shared : bool;
}

let error message = CErrors.user_err (Pp.str message)

let parent_combinations_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.parent-combinations"

let local_info_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.local-info"

let owned_key_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.owned-key"

let query_metadata predicate conversion input =
  let open Elpi.API in
  let module Vernac = Elpi_plugin.Rocq_elpi_vernacular in
  let loc = Option.default (Loc.make_loc (0, 0)) (Loc.get_current_command_loc ()) in
  let program = match Vernac.Interp.get_and_compile ~loc ["minks"; "mixin"] with
    | Some (program, _) -> program
    | None -> error "Missing Minks mixin program." in
  let query state =
    let state = State.set Elpi_plugin.Rocq_elpi_builtins.base state (Some program) in
    let state, input, goals = conversion.Conversion.embed ~depth:0 state input in
    let state, output = FlexibleData.Elpi.make ~name:"Result" state in
    let result = RawData.mkUnifVar output ~args:[] state in
    state, RawData.mkAppGlobal predicate input [result], goals in
  match Vernac.Interp.run ~loc program (Vernac.Fun query) with
  | Execute.Success solution -> Some solution
  | Execute.Failure -> None
  | Execute.NoMoreSteps -> error "Elpi step limit reached while reading Minks metadata."

let parent_combinations parents =
  let open Elpi.API in
  let open Elpi.Builtin in
  let reference = Elpi_plugin.Rocq_elpi_HOAS.gref in
  let solution = match query_metadata parent_combinations_pred (BuiltInData.list reference) parents with
    | Some solution -> solution
    | None -> error "Expected a registered Minks mixin." in
  let fields = BuiltInData.list (pair BuiltInData.string (pair bool reference)) in
  let shapes = option (pair reference fields) in
  let roles = BuiltInData.list (option (option (pair BuiltInData.string reference))) in
  let results = BuiltInData.list (pair roles shapes) in
  let _, result, _ = results.readback ~depth:0 solution.state
      (Data.StrMap.find "Result" solution.assignments) in
  let role = function
    | None -> Value
    | Some None -> Mixin None
    | Some (Some (key, projection)) -> Mixin (Some { spelling = Id.of_string key; projection }) in
  List.map (fun (rs, shape) -> List.map role rs, shape) result

(* Regular clauses participate in module substitution. Read a closed module
   in a snapshot so qualified access never opens names in the caller. *)
let in_module path predicate conversion input ~depth target =
  let open Elpi.API in
  (* Open modules already contribute their clauses to the running program.
     Only finished modules have a separate environment to consult. *)
  (try ignore (Environ.lookup_module path (Global.env ()))
   with Not_found -> raise BuiltInPredicate.No_clause);
  Vernacstate.System.protect (fun () ->
    Declaremods.Interp.import_module Libobject.unfiltered ~export:Lib.Import path;
    match query_metadata predicate conversion input with
    | None -> raise BuiltInPredicate.No_clause
    | Some solution ->
      match solution.relocate_assignment_to_runtime ~target ~depth "Result" with
      | Ok term -> term
      | Error msg -> error ("Could not read qualified Minks metadata: " ^ msg)) ()

type parent_arguments =
  | Regular of (constr_expr * explicitation CAst.t option) list
  | Explicit of constr_expr list

let read_parent parent =
  match parent.CAst.v with
  | CRef (name, instance) -> name, instance, Regular []
  | CApp ({ CAst.v = CRef (name, instance); _ }, args) -> name, instance, Regular args
  | CAppExpl ((name, instance), args) -> name, instance, Explicit args
  | _ -> error "Expected a parent mixin applied to its ordinary parameters."

let qualify reference = Libnames.qualid_of_path (Nametab.path_of_global reference)

let variable id = CAst.make (CRef (Libnames.qualid_of_ident id, None))

let parameter name kind ty =
  let binder = CLocalAssum ([CAst.make (Name name)], None, kind, ty) in
  { name; binder }

let raw_level level =
  if Univ.Level.is_set level then CSet else CRawType level

let quality_syntax qualities quality =
  match Sorts.Quality.var_index quality with
  | Some i -> qualities.(i)
  | None -> CRawQuality quality

let level_syntax levels level =
  match Univ.Level.var_index level with
  | Some i -> levels.(i)
  | None -> Glob_term.UNamed (raw_level level)

let instance_syntax (qualities, levels) instance =
  let qs, us = UVars.Instance.to_array instance in
  if Array.length qs = 0 && Array.length us = 0 then None
  else
    Some (Array.to_list (Array.map (quality_syntax qualities) qs),
          Array.to_list (Array.map (level_syntax levels) us))

let application reference instance args =
  CAst.make (CAppExpl ((qualify reference, instance), args))

(* Retain the terms that Rocq inserted at the selected ordinary inputs. *)
let dependency_type parent_instance ty context inputs =
  let head, operands = Constr.decompose_app_list ty in
  let reference, instance =
    match Constr.kind head with
    | Ind (ind, instance) -> GlobRef.IndRef ind, instance
    | Const (constant, instance) -> GlobRef.ConstRef constant, instance
    | _ -> error "Expected a parent mixin parameter indexed by earlier parameters."
  in
  let rec argument operand =
    match Constr.kind operand with
    | Rel i -> List.nth inputs (i - 1)
    | Var id -> variable id
    | _ ->
      let fn, args = Constr.decompose_app_list operand in
      let global = match Constr.kind fn with
        | Const (c, u) -> Some (GlobRef.ConstRef c, u)
        | Ind (i, u) -> Some (GlobRef.IndRef i, u)
        | Construct (c, u) -> Some (GlobRef.ConstructRef c, u)
        | _ -> None in
      match global with
      | Some (ref, u) ->
        let levels = Option.bind parent_instance (fun i -> instance_syntax i u) in
        application ref levels (List.map argument args)
      | None ->
        (* Close the inherited term over its native telescope before applying
           the child's terms. Binders inside the inherited term cannot capture
           free names in the supplied arguments. *)
        let closed = Term.it_mkLambda_or_LetIn operand context in
        let env = Global.env () in
        let flags = PrintingFlags.make_raw (PrintingFlags.current ()) in
        let fn = Constrextern.extern_constr ~flags env (Evd.from_env env)
          (EConstr.of_constr closed) in
        Constrexpr_ops.mkAppC (fn, List.rev inputs)
  in
  reference, instance, List.map argument operands

(* Keep the written entries for the generated binder. Compare explicit entries
   in the child's universe graph without adding equalities to make them fit. *)
let merge_instance env sigma reference inherited incoming =
  match inherited, incoming with
  | None, instance | instance, None -> instance
  | Some (qs, us), Some (qs', us') ->
    let resolve sigma instance =
      let sigma, term = Constrintern.interp_constr_evars env sigma
          (application reference instance []) in
      sigma, snd (EConstr.destRef sigma term) in
    let sigma, left = resolve sigma inherited in
    let sigma, right = resolve sigma incoming in
    let entries inst = UVars.Instance.to_array (EConstr.EInstance.kind sigma inst) in
    let lq, lu = entries left and rq, ru = entries right in
    let merge hole equal xs ys left right =
      List.mapi (fun i (x, y) ->
        if hole x then y
        else if hole y || equal left.(i) right.(i) then x
        else error "Inherited universe instances disagree for a shared mixin."
      ) (List.combine xs ys) in
    let qualities = merge (function CQAnon _ -> true | _ -> false)
        (UState.check_eq_quality (Evd.ustate sigma)) qs qs' lq rq in
    let levels = merge (function Glob_term.UAnonymous _ -> true | _ -> false)
        (UGraph.check_eq_level (Evd.universes sigma)) us us' lu ru in
    Some (qualities, levels)

let dependency_parameter reference name instance arguments =
  let ty = application reference instance arguments in
  parameter name (Generalized (Glob_term.MaxImplicit, true)) ty

let binder_name reference reserved key =
  let base = match key with
    | Some key -> key.spelling
    | None ->
      let name = Libnames.qualid_basename (qualify reference) in
      Id.of_string (String.uncapitalize_ascii (Id.to_string name)) in
  Namegen.next_ident_away base reserved

let add_dependency env sigma reserved dependencies reference instance arguments written_key key =
  let same d =
    (match d.selection with Witness r -> Environ.QGlobRef.equal env r reference | Ordinary -> false) &&
    (match d.key, key with Some x, Some y -> same_selected_key x y | None, None -> true | _ -> false) in
  match List.filter same dependencies with
  | [d] ->
    if List.length d.arguments <> List.length arguments then
      error "Inherited parents disagree on the arity of a shared mixin.";
    let instance = merge_instance env sigma reference d.instance instance in
    let name = d.parameter.name in
    let parameter = dependency_parameter reference name instance d.arguments in
    let updated = List.map (fun item ->
      if same item then { d with instance; parameter; shared = true } else item
    ) dependencies in
    updated, name
  | [] ->
    let name = binder_name reference reserved written_key in
    let parameter = dependency_parameter reference name instance arguments in
    { key; binder_key = written_key; selection = Witness reference; arguments; instance; parameter; shared = false } :: dependencies, name
  | _ -> error "More than one selected component matches an inherited mixin."

let read_arguments reference = function
  (* With @ every ordinary slot takes the next positional argument. *)
  | Explicit args -> args, [], []
  | Regular args ->
    let implicits = Impargs.select_stronger_impargs (Impargs.implicits_of_global reference) in
    let positional, named = List.partition_map (fun (term, explicit) ->
      match Option.map (fun arg -> arg.CAst.v) explicit with
      | None -> Either.Left term
      | Some (ExplByName key) -> Either.Right (key, term)
      | Some (ExplByPos _) -> error "Supply an implicit ordinary parameter by name."
    ) args in
    positional, named, implicits

let take_argument kind ann positional named =
  let binder = Context.binder_name ann in
  let name = match binder with Name id -> Id.to_string id | Anonymous -> "_" in
  match kind with
  | Glob_term.Explicit ->
    (match positional with
     | value :: rest -> value, rest, named
     | [] -> error ("Missing explicit ordinary parameter " ^ name ^ " of the parent."))
  | Glob_term.NonMaxImplicit | Glob_term.MaxImplicit ->
    (match binder with
     | Name id ->
       (match List.assoc_opt id named with
        | Some value -> value, positional, List.remove_assoc id named
        | None -> error ("Pass implicit ordinary parameter " ^ name ^ " by name."))
     | Anonymous -> error "An implicit ordinary parameter used in extends must have a name.")

(* Struct parents take only ordinary inputs. Normalize named and positional
   arguments to the declaration order consumed by the layout generator. *)
let struct_arguments qid args =
  let reference = Nametab.global qid in
  let env = Global.env () in
  let ty, _ = Typeops.type_of_global_in_context env reference in
  let positional, named, implicits = read_arguments reference args in
  let rec collect env ty statuses positional named =
    match Constr.kind (Reduction.whd_all env ty) with
    | Prod (ann, domain, body) ->
      let status, rest = match statuses with
        | [] -> None, [] | x :: xs -> x, xs in
      let term, positional, named =
        take_argument (Impargs.binding_kind_of_status status) ann positional named in
      let env = Environ.push_rel (Context.Rel.Declaration.LocalAssum (ann, domain)) env in
      term :: collect env body rest positional named
    | _ ->
      if positional <> [] || named <> [] then error "Unexpected or repeated parent argument.";
      []
  in
  collect env ty implicits positional named

(* A virtual mixin retains the ordinary binders of the exported layout. *)
let add_ordinary_field instance key ty ctx inputs reserved dependencies =
  let ty, arguments = match Constr.kind ty with
    | Sort (Sorts.Type u) ->
      let sort = match instance, Univ.Universe.level u with
        | Some (_, levels), Some level ->
          (match level_syntax levels level with
           | Glob_term.UNamed level -> None, Glob_term.UNamed [level, 0]
           | Glob_term.UAnonymous rigid -> None, Glob_term.UAnonymous rigid)
        | _ -> Constrexpr_ops.expr_Type_sort in
      CAst.make (CSort sort), []
    | _ ->
      let head, levels, args = dependency_type instance ty ctx inputs in
      let levels = Option.bind instance (fun i -> instance_syntax i levels) in
      application head levels args, args in
  let same d = match d.selection, d.key with
    | Ordinary, Some k -> same_selected_key key k
    | _ -> false in
  match List.find_opt same dependencies with
  | Some d ->
    List.map (fun item -> if same item then { item with shared = true } else item)
      dependencies, d.parameter.name
  | None ->
    let name = Namegen.next_ident_away key.spelling reserved in
    let parameter = parameter name (Default Glob_term.Explicit) ty in
    { key = Some key; binder_key = Some key; selection = Ordinary; arguments; instance = None;
      parameter; shared = false } :: dependencies, name

(* Rocq's concrete-syntax equality deliberately ignores the payload of
   tactic terms and holes. Such applications need their own typing check. *)
let rec needs_elaboration () found expr =
  found || match expr.CAst.v with
  | CGenarg _ | CGenargGlob _ | CHole _ | CEvar _ -> true
  | _ -> Constrexpr_ops.fold_constr_expr_with_binders (fun _ () -> ())
      needs_elaboration () false expr

let same_application a b =
  not (needs_elaboration () false a) && Constrexpr_ops.constr_expr_eq a b

let expand_combination env sigma reference syntax_instance instance (constructor, fields) inputs dependencies reserved views =
  let ctor_ty, _ = Typeops.type_of_global_in_context env constructor in
  let rec skip count ctx ty =
    if count = 0 then ctx, ty else
    match Constr.kind ty with
    | Prod (ann, domain, rest) ->
      skip (count - 1) (Context.Rel.Declaration.LocalAssum (ann, domain) :: ctx) rest
    | _ -> error "Invalid fixed parameters in the exported mixin."
  in
  let rec expand dependencies reserved ctx inputs keys ty =
    match keys, Constr.kind ty with
    | (name, (ordinary, projection)) :: keys, Prod (ann, ty, rest) ->
      let key = { spelling = Id.of_string name; projection } in
      let dependencies, name =
        if ordinary then
          add_ordinary_field instance key ty ctx inputs reserved dependencies
        else
          let component, levels, arguments = dependency_type instance ty ctx inputs in
          let levels = Option.bind instance (fun i -> instance_syntax i levels) in
          add_dependency env sigma reserved dependencies component levels arguments (Some key) (Some key) in
      expand dependencies (Id.Set.add name reserved)
        (Context.Rel.Declaration.LocalAssum (ann, ty) :: ctx) (variable name :: inputs) keys rest
    | [], (Ind _ | App _) -> dependencies, reserved, List.rev inputs
    | _ -> error "The exported mixin does not match its component metadata."
  in
  let ctx, ty = skip (List.length inputs) [] ctor_ty in
  let deps, reserved, args = expand dependencies reserved ctx inputs fields ty in
  let value = application constructor syntax_instance args in
  if List.exists (function
    | CLocalDef (_, _, previous, _) -> same_application previous value
    | _ -> false) views then deps, reserved, views
  else
    let name = binder_name reference reserved None in
    let binder = CLocalDef (CAst.make (Name name), None, value, None) in
    deps, Id.Set.add name reserved, binder :: views

(* The constructor of each virtual parent checks its selected components.
   For ordinary parents Rocq must also check the selected witness against
   each requested type, even if the class body ignores that parent. *)
let check_parent_uses reserved field_names dependencies uses =
  let declared = List.filter_map (fun d -> match d.selection with
    | Witness ref -> Some (d.parameter.name, application ref d.instance d.arguments)
    | Ordinary -> None) dependencies in
  let check (used, known, checks) (name, expected) =
    if List.exists (fun (id, ty) ->
      Id.equal id name && same_application ty expected) known
    then used, known, checks
    else
      let taken id = Id.Set.mem id used ||
        Nametab.locate_extended_all (Libnames.qualid_of_ident id) <> [] in
      let id = Namegen.next_ident_away_from (Id.of_string "minks_shared") taken in
      let local = CLocalDef (CAst.make (Name id), None, variable name, Some expected) in
      Id.Set.add id used, (name, expected) :: known, local :: checks in
  let _, _, checks = List.fold_left check
    (Id.Set.union reserved field_names, declared, []) uses in
  List.rev checks

(* The prefix and the public class are elaborated in separate universe
   contexts. Keep named levels and let Rocq infer fresh, unnamed levels
   again when it checks the public declaration. *)
let scoped_term env sigma value =
  let flags = PrintingFlags.make_raw (PrintingFlags.current ()) in
  let detype = { flags.detype with universes = true; qualities = true } in
  let hole = Glob_term.UAnonymous { rigid = UState.UnivFlexible false } in
  let quality = function CRawQuality (Sorts.Quality.QVar _) -> CQAnon None | q -> q in
  let level = function Glob_term.UNamed (CRawType _) -> hole | u -> u in
  let instance = Option.map (fun (qs, us) -> List.map quality qs, List.map level us) in
  let rec reopen () expr =
    let expr = Constrexpr_ops.map_constr_expr_with_binders (fun _ () -> ()) reopen () expr in
    CAst.map (function
      | CRef (r, u) -> CRef (r, instance u)
      | CAppExpl ((r, u), args) -> CAppExpl ((r, instance u), args)
      | CProj (p, (r, u), args, t) -> CProj (p, (r, instance u), args, t)
      | CArray (u, xs, v, t) -> CArray (instance u, xs, v, t)
      | CSort (q, Glob_term.UNamed us)
        when List.exists (function CRawType _, _ -> true | _ -> false) us ->
        CSort (Option.map quality q, hole)
      | term -> term) expr in
  reopen () (Constrextern.extern_constr ~flags:{ flags with detype } env sigma value)

(* Elaborate the ordinary actuals in the prefix of completed parents.
   The holes for inherited positions provide expected types for dependent
   arguments. The component table supplies the actual witnesses below. *)
let scoped_arguments env locals sigma reference instance roles kinds typ positional named =
  let rec collect ty roles kinds pos named = match roles, Constr.kind ty with
    | _, LetIn (_, v, _, body) -> collect (Vars.subst1 v body) roles kinds pos named
    | role :: rest, Prod (ann, _, body) ->
      let kind, kinds = match kinds with [] -> None, [] | k :: ks -> k, ks in
      let arg, pos, named = match role with
        | Mixin _ -> CAst.make (CHole None), pos, named
        | Value -> take_argument (Impargs.binding_kind_of_status kind) ann pos named in
      arg :: collect body rest kinds pos named
    | [], Sort _ when pos = [] && named = [] -> []
    | _ -> error "Unexpected or repeated ordinary argument in extends." in
  let args = collect typ roles kinds positional named in
  let sigma, checked = Constrintern.interp_type_evars env sigma
    (application reference instance args) in
  let _, values = EConstr.decompose_app_list sigma checked in
  List.filter_map Fun.id (List.map2 (fun role value -> match role with
    | Mixin _ -> None
    | Value ->
      if Evarutil.has_undefined_evars sigma value then
        error "Unresolved ordinary argument in the scope of this parent.";
      let value = List.fold_left (fun value d -> match d with
        | Context.Named.Declaration.LocalDef (ann, rhs, _) ->
          EConstr.Vars.replace_vars sigma [Context.binder_name ann, rhs] value
        | _ -> value) value locals in
      Some (scoped_term env sigma value)
  ) roles values)

let rec reserve_actual_names () names expr =
  let names = match expr.CAst.v with
    | CRef (qid, _) | CAppExpl ((qid, _), _) when Libnames.qualid_is_ident qid ->
      Id.Set.add (Libnames.qualid_basename qid) names
    | _ -> names in
  Constrexpr_ops.fold_constr_expr_with_binders (fun _ () -> ())
    reserve_actual_names () names expr

(* Read the identity and class head of every selected component before
   matching bare requirements. A projection's result retains the head even
   when its indices depend on earlier fields. *)
let candidate_keys env shapes =
  let add table key =
    let ty, _ = Typeops.type_of_global_in_context env key.projection in
    let rec result_type ty = match Constr.kind ty with
      | Prod (_, _, body) -> result_type body
      | LetIn (_, value, _, body) -> result_type (Vars.subst1 value body)
      | _ -> ty in
    let result = result_type ty in
    let head, _ = Constr.decompose_app_list result in
    match Constr.kind head with
    | Ind (ind, _) ->
      let reference = GlobRef.IndRef ind in
      let previous = Option.default [] (GlobRef.Map_env.find_opt reference table) in
      if List.exists (same_selected_key key) previous then table
      else GlobRef.Map_env.add reference (key :: previous) table
    | _ -> table in
  List.fold_left (fun table (roles, shape) ->
    let table = List.fold_left (fun table -> function
      | Mixin (Some key) -> add table key | _ -> table) table roles in
    match shape with
    | None -> table
    | Some (_, fields) -> List.fold_left (fun table -> function
      | name, (false, projection) -> add table { spelling = Id.of_string name; projection }
      | _ -> table) table fields
  ) GlobRef.Map_env.empty shapes

exception Choose_key of GlobRef.t * selected_key list

let inheritance universes header own field_names parents =
  let env = Global.env () in
  let sigma, _, _ = Constrintern.interp_cumul_univ_decl_opt env universes in
  let shapes = if parents = [] then [] else parent_combinations (List.map (fun (r, _, _) -> r) parents) in
  let keys = candidate_keys env shapes in
  let inherit_parent choices (dependencies, reserved, views, uses) (reference, syntax_instance, args) (roles, combination) =
    let positional, named, implicits = read_arguments reference args in
    let ty, context = Typeops.type_of_global_in_context env reference in
    let scope = header @ List.rev_map (fun d -> d.parameter.binder) dependencies @
      List.rev views in
    let sigma, (_, ((scope_env, locals), _, _)) =
      Constrintern.interp_named_context_evars env sigma scope in
    let values = scoped_arguments scope_env locals sigma reference syntax_instance
      roles implicits ty positional named in
    let reserved = List.fold_left (reserve_actual_names ()) reserved values in
    let instance = Option.map (fun (qs, us) ->
      if (List.length qs, List.length us) <> UVars.AbstractContext.size context then
        error "Wrong number of universe arguments for the parent mixin.";
      Array.of_list qs, Array.of_list us) syntax_instance
    in
    let add dependencies reserved reference instance arguments key =
      let selected = match key, GlobRef.Map_env.find_opt reference keys with
        | None, Some candidates ->
          (match GlobRef.Map_env.find_opt reference choices with
           | Some key -> key | None -> raise (Choose_key (reference, candidates)))
        | _ -> key in
      let dependencies, name =
        add_dependency env sigma reserved dependencies reference instance arguments key selected in
      dependencies, Id.Set.add name reserved, name
    in
    let rec add_parameters dependencies reserved ctx inputs roles rest values =
      match roles, Constr.kind rest with
      | _, LetIn (_, value, _, rest) ->
        add_parameters dependencies reserved ctx inputs roles (Vars.subst1 value rest) values
      | Mixin key :: roles, Prod (ann, ty, rest) ->
        let dependency, levels, arguments = dependency_type instance ty ctx inputs in
        let levels = Option.bind instance (fun i -> instance_syntax i levels) in
        let dependencies, reserved, name = add dependencies reserved dependency levels arguments key in
        add_parameters dependencies reserved (Context.Rel.Declaration.LocalAssum (ann, ty) :: ctx)
          (variable name :: inputs) roles rest values
      | Value :: roles, Prod (ann, ty, rest) ->
        let expr, values = match values with x :: xs -> x, xs | [] -> assert false in
        add_parameters dependencies reserved (Context.Rel.Declaration.LocalAssum (ann, ty) :: ctx)
          (expr :: inputs) roles rest values
      | [], Sort _ ->
        (match combination with
         | None ->
           let arguments = List.rev inputs in
           let deps, reserved, name =
             add dependencies reserved reference syntax_instance arguments None in
           let expected = application reference syntax_instance arguments in
           deps, reserved, views, (name, expected) :: uses
         | Some shape ->
           let deps, reserved, views = expand_combination env sigma reference syntax_instance
             instance shape inputs dependencies reserved views in
           deps, reserved, views, uses)
      | _ -> error "The parent mixin parameters do not match its Minks declaration."
    in
    add_parameters dependencies reserved [] [] roles ty values
  in
  let elaborate choices =
    let dependencies, reserved, views, uses =
      List.fold_left2 (inherit_parent choices) ([], own, [], []) parents shapes in
    let checks = check_parent_uses reserved field_names dependencies (List.rev uses) in
    let inherited = List.rev dependencies and views = List.rev views @ checks in
    if not (GlobRef.Map_env.is_empty choices) then begin
      let binders = header @ List.map (fun d -> d.parameter.binder) inherited @ views in
      ignore (Constrintern.interp_named_context_evars env sigma binders)
    end;
    inherited, views in
  (* Keep inclusion-maximal sets of shared requirements, not the first
     typable choice. A fresh witness is a fallback, never an additional
     ambiguity when the same requirements can all be shared. *)
  let ambiguous () =
    error "Ambiguous inherited mixin: multiple compatible component selections." in
  let strictly_included a b =
    GlobRef.Set_env.subset a b && not (GlobRef.Set_env.equal a b) in
  let solutions = ref [] and failure = ref None in
  let rec search choices fresh =
    if not (List.exists (fun (omitted, _) -> strictly_included omitted fresh) !solutions) then
      match elaborate choices with
      | result ->
        if GlobRef.Set_env.is_empty fresh &&
           List.exists (fun (old, _) -> GlobRef.Set_env.is_empty old) !solutions then ambiguous ();
        solutions := (fresh, result) :: List.filter (fun (old, _) ->
          not (strictly_included fresh old)) !solutions
      | exception Choose_key (reference, candidates) ->
        List.iter (fun key ->
          search (GlobRef.Map_env.add reference (Some key) choices) fresh) candidates;
        search (GlobRef.Map_env.add reference None choices) (GlobRef.Set_env.add reference fresh)
      | exception exn when CErrors.noncritical exn ->
        failure := Some (Exninfo.capture exn) in
  search GlobRef.Map_env.empty GlobRef.Set_env.empty;
  match !solutions with
  | [_, (inherited, views)] ->
    (* Check the public names after resolving sharing. A name collision
       must not make a different component assignment win. *)
    List.iter (fun d -> match d.binder_key with
      | Some key when not (Id.equal key.spelling d.parameter.name) ->
        error ("Inherited component key " ^ Id.to_string key.spelling ^
               " is already in scope; its parameter cannot be renamed.")
      | _ -> ()) inherited;
    inherited, views
  | [] -> Exninfo.iraise (Option.get !failure)
  | _ -> ambiguous ()

(* Rocq assigns names to anonymous class binders and can generalize several
   ordinary parameters from a single binder. Read that telescope for metadata
   and name reservation; pass the original binders to the native declaration. *)
let parameter_names universes binders =
  List.iter (function CLocalAssum _ -> ()
    | _ -> error "Expected a parameter binder in the declaration header.") binders;
  let env = Global.env () in
  let sigma, _, _ = Constrintern.interp_cumul_univ_decl_opt env universes in
  let _, context = Constrintern.intern_context env ~bound_univs:(Evd.universe_binders sigma)
      Constrintern.empty_internalization_env binders in
  List.rev_map (fun (name, _, _, _, _) -> name) context

(* Elaborate the telescope with all ordinary inputs in scope. Rocq resolves
   the dependencies inside notations, implicit applications and projections.
   Only then choose the public order of its binders. *)
let parameter_references universes ordinary inherited =
  let env = Global.env () in
  let sigma, _, _ = Constrintern.interp_cumul_univ_decl_opt env universes in
  let binders = ordinary @
    List.map (fun d -> d.parameter.binder) inherited in
  let sigma, (_, ((env, ctx), _, _)) =
    Constrintern.interp_named_context_evars env sigma binders in
  List.fold_left (fun refs d ->
    let id = Context.Named.Declaration.get_id d in
    Id.Map.add id (Termops.global_vars_set_of_decl env sigma d) refs
  ) Id.Map.empty ctx

let order_witnesses references inherited =
  let rec order pending =
    match pending with
    | [] -> []
    | _ ->
      let ready d = Id.Set.for_all (fun arg ->
        not (List.exists (fun prior -> Id.equal prior.parameter.name arg) pending)
      ) (Id.Map.find d.parameter.name references) in
      let next = match List.find_opt (fun d -> d.shared && ready d) pending with
        | Some d -> d
        | None -> (match List.find_opt ready pending with
          | Some d -> d
          | None -> error "Cyclic inherited mixin dependencies.") in
      next :: order (List.filter (fun d ->
        not (Id.equal d.parameter.name next.parameter.name)) pending)
  in
  order inherited

let add_to_declaration parents decl =
  let ((name, (binders, extra), sort, fields), notations) = decl in
  let _, (_, universes) = name in
  let ordinary = parameter_names universes binders in
  let own = List.fold_left (fun set name ->
    match name with Name id -> Id.Set.add id set | Anonymous -> set
  ) Id.Set.empty ordinary in
  let visible = Id.Set.union own (Environ.ids_of_named_context_val
    (Environ.named_context_val (Global.env ()))) in
  let field_names = match fields with
    | Vernacexpr.RecordDecl (_, entries, _) ->
      List.fold_left (fun names (field, _) ->
        let field_name = match field with
          | Vernacexpr.AssumExpr (n, _, _) | Vernacexpr.DefExpr (n, _, _, _) -> n in
        match field_name.CAst.v with
        | Name id -> Id.Set.add id names | Anonymous -> names) Id.Set.empty entries
    | _ -> assert false in
  let inherited, views = inheritance universes binders visible field_names parents in
  let references = if inherited = [] then Id.Map.empty
    else parameter_references universes binders inherited in
  let inherited = order_witnesses references inherited in
  let inherited_binders, inherited_roles = List.split (List.map (fun d ->
    let role = match d.selection with Witness _ -> Mixin d.key | Ordinary -> Value in
    d.parameter.binder, role) inherited) in
  let roles = List.map (fun _ -> Value) ordinary @ inherited_roles in
  let witnesses = List.filter_map (fun d -> match d.selection with
    | Witness ref -> Some ref | Ordinary -> None) inherited in
  ((name, (binders @ inherited_binders @ views, extra), sort, fields), notations), roles, witnesses

let () =
  let open Elpi.API in
  let open BuiltInPredicate in
  let module Rocq = Elpi_plugin.Rocq_elpi_HOAS in
  let global ~depth hyps constraints state =
    let state, context, _, goals =
      Rocq.get_global_env_current_sigma ~depth hyps constraints state in
    state, context, constraints, goals in
  ignore (BuiltIn.declare ~file_name:"minks.combinations" [
    BuiltIn.MLConstants [parent_combinations_pred; local_info_pred; owned_key_pred];
    BuiltIn.LPCode {|
      typeabbrev export-field (pair id (pair bool gref)).
      pred minks.parent-combinations i:list gref,
          o:list (pair (list role) (option (pair gref (list export-field)))).
      pred minks.local-info i:gref, o:module-info.
      pred minks.owned-key i:(pair modpath id), o:gref.
    |};
    BuiltIn.MLCode (Pred ("minks.add-record",
      In (BuiltInData.string, "Record name",
      CIn (Packed_record.telescope, "Field telescope",
      Out (Rocq.inductive, "Structure",
      Full (global, "Declare a Rocq record with stored and computed fields.")))),
      (fun name telescope _ ~depth:_ _ _ state ->
        if State.get Elpi_plugin.Rocq_elpi_builtins.tactic_mode state then
          error "A packed record must be declared by a command.";
        let ind = Packed_record.declare ~scoped_term name (Rocq.get_sigma state) telescope in
        Rocq.grab_global_env ~uctx:Univ.ContextSet.empty state, ((), Some ind), [])),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.register-keys",
      In (Rocq.inductive, "Structure",
      In (BuiltInData.list BuiltInData.string, "Original field names",
      In (BuiltInData.list Rocq.gref, "Origin projections",
      In (BuiltInData.list BuiltInData.string, "Locally declared names",
      Easy "Check and register component identities in constructor order.")))),
      (fun ind names sources locals ~depth:_ -> Component_keys.register ind names sources locals)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.inspect-key",
      In (BuiltInData.string, "Registered key name",
      In (BuiltInData.list Rocq.gref, "Keys visible at the query site",
      In (BuiltInData.list Rocq.gref, "Projections for matching key aliases",
      In (BuiltInData.list Rocq.gref, "References resolved by Rocq",
      Easy "Describe each matching component and how the name selects it.")))),
      (fun name keys aliases refs ~depth:_ -> match Component_keys.inspect name keys aliases refs with
        | [] -> raise No_clause
        | results -> List.iter Feedback.msg_notice results)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.same-key",
      In (Rocq.gref, "Source projection",
      In (Rocq.gref, "Target projection",
      Easy "Compare the registered identities of two stored fields.")),
      (fun p q ~depth:_ -> if not (Component_keys.same_key p q) then raise No_clause)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.stored-projections",
      In (Rocq.inductive, "Structure",
      Out (BuiltInData.list Rocq.gref, "Component projections",
      Easy "Read the projections of constructor arguments in declaration order.")),
      (fun ind _ ~depth:_ ->
        (), Some (Packed_record.stored_projections ind))),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.scoped-key",
      In (Rocq.modpath, "Declaring module", In (BuiltInData.string, "Key",
      Out (BuiltInData.poly "gref", "Original component projection",
      Full (global, "Read a component key from a closed module.")))),
      (fun path key _ ~depth _ _ state ->
        let target = Option.get (State.get Elpi_plugin.Rocq_elpi_builtins.base state) in
        let input = Elpi.Builtin.pair Rocq.modpath BuiltInData.string in
        let data = in_module path owned_key_pred input (path, key) ~depth target in
        state, ((), Some data), [])),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.scoped-info",
      In (Rocq.inductive, "Qualified declaration",
      Out (BuiltInData.poly "module-info", "Metadata from its defining module",
      Full (global, "Read a closed module without importing it in the client."))),
      (fun ind _ ~depth _ _ state ->
        let target = Option.get (State.get Elpi_plugin.Rocq_elpi_builtins.base state) in
        let data = in_module (MutInd.modpath (fst ind)) local_info_pred Rocq.gref
            (GlobRef.IndRef ind) ~depth target in
        state, ((), Some data), [])),
      BuiltIn.DocAbove);
  ])
