open Names
open Constrexpr

type parameter = {
  name : Id.t;
  binder : local_binder_expr;
}

type selected_key = { spelling : Id.t; projection : GlobRef.t }
(* Elpi supplies canonical origin projections. A module alias can still give
   the same Rocq reference two user paths. *)
let same_selected_key x y =
  Environ.QGlobRef.equal (Global.env ()) x.projection y.projection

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

let plan_parents_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.plan-parents"

let local_info_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.local-info"

let local_origin_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.local-origin"

let recheck_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.recheck-layout"

let local_entry_pred =
  Elpi.API.RawData.Constants.declare_global_symbol "minks.local-entry"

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
  | Execute.NoMoreSteps -> error "Elpi step limit reached in the Minks declaration query."

let key_conversion =
  Elpi.Builtin.pair Elpi.API.BuiltInData.string Elpi_plugin.Rocq_elpi_HOAS.gref

let parent_shapes =
  let open Elpi.API in
  let open Elpi.Builtin in
  let reference = Elpi_plugin.Rocq_elpi_HOAS.gref in
  let fields = BuiltInData.list (pair BuiltInData.string (pair bool reference)) in
  let roles = BuiltInData.list (option (option key_conversion)) in
  BuiltInData.list (pair roles (option (pair reference fields)))

let selected_component =
  Elpi.Builtin.pair Elpi_plugin.Rocq_elpi_HOAS.gref (Elpi.Builtin.option key_conversion)

let witness_rows =
  let open Elpi.API.BuiltInData in
  list (Elpi.Builtin.pair string (Elpi.Builtin.pair Elpi.Builtin.bool (list string)))

let decode_shapes result =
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

(* Rocq substitutes references when a module functor is applied. A replay
   token names the declaration only: the descriptor lives in the Elpi DB. *)
let validate_substitution ind =
  let path = MutInd.modpath (fst ind) in
  Vernacstate.System.protect (fun () ->
    Declaremods.Interp.import_module Libobject.unfiltered ~export:Lib.Import path;
    match query_metadata recheck_pred Elpi_plugin.Rocq_elpi_HOAS.gref (GlobRef.IndRef ind) with
    | Some _ -> ()
    | None -> error "Missing substituted Minks component layout.") ()

let replay_keys =
  let obj = Libobject.superglobal_object "MINKS-CHECK-LAYOUT" ~cache:(fun (ind, changed) ->
      if changed then validate_substitution ind)
    ~discharge:(fun token -> Some token)
    ~subst:(Some (fun (subst, (ind, changed)) ->
      let next = Mod_subst.subst_ind subst ind in
      next, changed || not (Ind.UserOrd.equal next ind))) in
  Libobject.declare_object obj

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

(* Elpi compares assignments by their selected keys, not by inspecting Rocq
   syntax. Keep each successful native telescope opaque and return the winner
   without elaborating the user's terms a second time. *)
type checked_plan = <
  inherited : dependency list;
  views : local_binder_expr list;
  rows : (string * (bool * string list)) list;
>

let checked_plan : checked_plan Elpi.API.Conversion.t =
  Elpi.API.OpaqueData.declare {
    name = "minks-checked-plan"; doc = "A checked native inheritance telescope.";
    pp = (fun fmt _ -> Format.pp_print_string fmt "<checked inheritance>");
    compare = (fun a b -> Int.compare (Oo.id a) (Oo.id b)); hash = Oo.id;
    hconsed = false; constants = [];
  }

let registration = ref None
let native_check = ref None

let inheritance universes header own field_names parents =
  let env = Global.env () in
  let sigma, _, _ = Constrintern.interp_cumul_univ_decl_opt env universes in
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
      let selected = match key with
        | Some _ -> key
        | None -> Option.default None (GlobRef.Map_env.find_opt reference choices) in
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
  let failure = ref None in
  let check shapes assignments =
    let choices = List.fold_left (fun map (head, choice) ->
      let key = Option.map (fun (name, projection) ->
        { spelling = Id.of_string name; projection }) choice in
      GlobRef.Map_env.add head key map) GlobRef.Map_env.empty assignments in
    let dependencies, reserved, views, uses =
      List.fold_left2 (inherit_parent choices) ([], own, [], []) parents (decode_shapes shapes) in
    let checks = check_parent_uses reserved field_names dependencies (List.rev uses) in
    let inherited = List.rev dependencies and views = List.rev views @ checks in
    if not (GlobRef.Map_env.is_empty choices) then begin
      let binders = header @ List.map (fun d -> d.parameter.binder) inherited @ views in
      ignore (Constrintern.interp_named_context_evars env sigma binders)
    end;
    inherited, views in
  let rows inherited =
    (* Check the public names after resolving sharing. A name collision
       must not make a different component assignment win. *)
    List.iter (fun d -> match d.binder_key with
      | Some key when not (Id.equal key.spelling d.parameter.name) ->
        error ("Inherited component key " ^ Id.to_string key.spelling ^
               " is already in scope; its parameter cannot be renamed.")
      | _ -> ()) inherited;
    let references = parameter_references universes header inherited in
    List.map (fun d ->
      let name = d.parameter.name in
      Id.to_string name, (d.shared, List.map Id.to_string
        (Id.Set.elements (Id.Map.find name references)))) inherited in
  let try_plan shapes assignments =
    match check shapes assignments with
    | inherited, views -> Some (object
        method inherited = inherited
        method views = views
        method rows = rows inherited
      end)
    | exception exn when CErrors.noncritical exn ->
      failure := Some (Exninfo.capture exn); None in
  let run () =
    let open Elpi.API in
    let refs = BuiltInData.list Elpi_plugin.Rocq_elpi_HOAS.gref in
    match query_metadata plan_parents_pred refs (List.map (fun (r, _, _) -> r) parents) with
    | None ->
      (match !failure with Some e -> Exninfo.iraise e | None -> error "Expected a registered Minks mixin.")
    | Some solution ->
      let result = Elpi.Builtin.pair checked_plan (BuiltInData.list BuiltInData.string) in
      let _, (plan, order), _ = result.readback ~depth:0 solution.state
          (Data.StrMap.find "Result" solution.assignments) in
      let by_name = List.fold_left (fun map d -> Id.Map.add d.parameter.name d map)
          Id.Map.empty plan#inherited in
      List.map (fun name -> Id.Map.find (Id.of_string name) by_name) order, plan#views in
  if parents = [] then [], []
  else Flags.with_modified_ref native_check (fun _ -> Some try_plan) run ()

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
  let inherited_binders, inherited_roles = List.split (List.map (fun d ->
    let role = match d.selection with
      | Witness head -> Some (head, Option.map (fun k -> Id.to_string k.spelling, k.projection) d.key)
      | Ordinary -> None in
    d.parameter.binder, role) inherited) in
  let roles = List.map (fun _ -> None) ordinary @ inherited_roles in
  ((name, (binders @ inherited_binders @ views, extra), sort, fields), notations), roles

let () =
  let open Elpi.API in
  let open BuiltInPredicate in
  let module Rocq = Elpi_plugin.Rocq_elpi_HOAS in
  let pair = Elpi.Builtin.pair and list = BuiltInData.list in
  let key_id = pair Rocq.gref (pair Elpi.Builtin.bool BuiltInData.string) in
  let entry = pair Rocq.inductive (pair BuiltInData.int (pair (list Rocq.implicit_kind) (list key_id))) in
  let open ContextualConversion in
  let metadata = Elpi.Builtin.quadruple key_id (list (Elpi.Builtin.option Rocq.implicit_kind))
      (list key_id) (list key_id) in
  let description = Elpi.Builtin.PPX.triple (!> Rocq.inductive) (!> metadata)
      Elpi_plugin.Rocq_elpi_builtins.closed_term in
  let global ~depth hyps constraints state =
    let state, context, _, goals =
      Rocq.get_global_env_current_sigma ~depth hyps constraints state in
    state, context, constraints, goals in
  let scoped_projection predicate p _ ~depth _ _ state =
    let target = Option.get (State.get Elpi_plugin.Rocq_elpi_builtins.base state) in
    let path = match p with GlobRef.ConstRef c -> Constant.modpath c | _ -> raise No_clause in
    let data = in_module path predicate Rocq.gref p ~depth target in
    state, ((), Some data), [] in
  ignore (BuiltIn.declare ~file_name:"minks.projection-search" [
    BuiltIn.MLCode (Pred ("minks.projection-enabled",
      In (Rocq.gref, "Projection", In (Rocq.gref, "Class",
      Easy "Check that the named projection hint has not been removed.")),
      (fun projection target ~depth:_ ->
        if not (Projection_hint.enabled projection target) then raise No_clause)),
      BuiltIn.DocAbove)]);
  ignore (BuiltIn.declare ~file_name:"minks.combinations" [
    BuiltIn.MLData checked_plan;
    BuiltIn.MLData Struct_syntax.binder;
    BuiltIn.MLCode (Pred ("minks.struct-syntax",
      Out (pair (list (pair Struct_syntax.binder (Elpi.Builtin.option (list BuiltInData.string))))
        (list (pair BuiltInData.string (Elpi.Builtin.option (list BuiltInData.string)))),
        "Field binders and exports", Easy "Read the parsed structure declaration."),
      (fun _ ~depth:_ -> match !Struct_syntax.current with
        | Some data -> (), Some data | None -> raise No_clause)), BuiltIn.DocAbove);
    BuiltIn.MLConstants [plan_parents_pred; local_info_pred; recheck_pred; local_origin_pred; local_entry_pred; owned_key_pred];
    BuiltIn.LPCode {|
      pred minks.plan-parents i:list gref, o:pair minks-checked-plan (list id).
      pred minks.recheck-layout i:gref, o:bool.
      pred minks.local-entry i:gref, o:key-entry.
      pred minks.local-origin i:gref, o:key-identity.
      pred minks.local-info i:gref, o:module-info.
      pred minks.owned-key i:(pair modpath id), o:gref.
    |};
    BuiltIn.MLCode (Pred ("minks.registration",
      Out (pair Rocq.inductive (pair (list Rocq.gref)
        (list (Elpi.Builtin.option selected_component))),
        "Native declaration, direct parents and ordered bindings",
        Easy "Read the metadata of the mixin currently being declared."),
      (fun _ ~depth:_ -> match !registration with
        | Some data -> (), Some data | None -> raise No_clause)), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.check-parents",
      In (parent_shapes, "Parent telescopes", In (list selected_component, "Selected components",
      Out (checked_plan, "Checked plan", Easy "Check this assignment in the native declaration context."))),
      (fun shapes choices _ ~depth:_ -> match !native_check with
        | Some check -> (match check shapes choices with
          | Some plan -> (), Some plan | None -> raise No_clause)
        | None -> raise No_clause)), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.witness-rows",
      In (checked_plan, "Checked plan", Out (witness_rows, "Dependency rows",
      Easy "Read dependencies from the selected native telescope.")),
      (fun plan _ ~depth:_ -> (), Some plan#rows)), BuiltIn.DocAbove);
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
    BuiltIn.MLCode (Pred ("minks.header-kinds",
      In (Rocq.inductive, "Record", Out (list Rocq.implicit_kind, "Ordinary binder kinds",
      Easy "Read the binding kinds in the current Rocq header.")),
      (fun ind _ ~depth:_ -> (), Some (Component_keys.header_kinds ind))), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.describe-entry",
      In (entry, "Registered field", COut (description, "Current component description",
      Full (global, "Read the checked field type, closed over its header and dependencies."))),
      (fun stored _ ~depth _ _ state ->
        let sigma, desc = Component_keys.descriptor (Global.env ()) (Rocq.get_sigma state) stored in
        let state, goals = Rocq.set_current_sigma ~depth state sigma in
        state, ((), Some desc), goals)), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.check-key",
      In (BuiltInData.string, "Key", In (entry, "First declaration", In (entry, "Current declaration",
      Easy "Compare checked native telescopes under their registered component identities."))),
      (fun name old current ~depth:_ ->
        Component_keys.check name old current)),
      BuiltIn.DocAbove);
    (* Rocq-Elpi 3.7 emits a record and its projections in add-indt, but
       omits its constructor. Use the registered name and invocation site. *)
    BuiltIn.MLCode (Pred ("minks.glob-record-constructor",
      In (Rocq.inductive, "Record",
      Full (global, "Emit the constructor declaration of an Elpi-created record.")),
      (fun ind ~depth:_ _ _ state ->
        if Dumpglob.dump () then begin
          let _, body = Inductive.lookup_mind_specif (Global.env ()) ind in
          let loc = State.get Elpi_plugin.Rocq_elpi_builtins_synterp.invocation_site_loc state
            |> Elpi_plugin.Rocq_elpi_utils.to_coq_loc in
          Array.iter (fun id -> Dumpglob.dump_definition (CAst.make ~loc id) false "constr")
            body.Declarations.mind_consnames
        end;
        state, (), [])),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.projection-hint",
      In (Rocq.gref, "Packed projection",
      In (Rocq.gref, "Target class",
      Easy "Register the shared selected-source tactic for this projection.")),
      (fun projection target ~depth:_ -> Projection_hint.register (Globnames.destConstRef projection) target)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.cut-assembly",
      In (BuiltInData.list Rocq.gref, "Component projections",
      In (Rocq.gref, "Interface constructor",
      Easy "Cut a projection followed immediately by its own constructor.")),
      (fun projections ctor ~depth:_ ->
        let open Hints in
        let atom reference = PathAtom (PathHints [reference]) in
        let alternatives = List.fold_left (fun path p -> PathOr (path, atom p))
          PathEmpty projections in
        let path = PathSeq (PathStar (PathAtom PathAny), PathSeq (alternatives, atom ctor)) in
        add_hints ~locality:Export [Class_tactics.typeclasses_db] (HintsCutEntry path))),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.print-key-reports",
      In (BuiltInData.string, "Inspected name",
      In (Elpi.Builtin.bool, "Qualify named keys",
      In (list (pair entry (pair (list Rocq.gref) (list Rocq.gref))),
          "Origins with their alias and projection paths",
      Easy "Print each selected key's paths and checked Rocq telescope."))),
      (fun name qualify groups ~depth:_ -> Component_keys.print_reports name qualify groups)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.scoped-entry",
      In (Rocq.gref, "Stored projection",
      Out (BuiltInData.poly "key-entry", "First declaration",
      Full (global, "Read a component descriptor in its defining module."))),
      scoped_projection local_entry_pred), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.scoped-origin",
      In (Rocq.gref, "Stored projection",
      Out (BuiltInData.poly "key-identity", "Origin projection and original key",
      Full (global, "Read a projection origin in its defining module."))),
      scoped_projection local_origin_pred), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.stored-slot",
      In (Rocq.gref, "Projection", Out (pair Rocq.inductive BuiltInData.int, "Record and stored-field index",
      Easy "Locate a constructor field, excluding computed projections.")),
      (fun p _ ~depth:_ ->
        let env = Global.env () in
        let projection = match p with GlobRef.ConstRef c -> c | _ -> raise No_clause in
        let record = try Structures.Structure.find_from_projection env projection with Not_found -> raise No_clause in
        let index = List.find_index (Environ.QGlobRef.equal env p)
          (Packed_record.stored_projections record.name) in
        let mind, packet = record.name in
        (* Match the access path of the projection, not the last opened alias. *)
        let path = KerName.make (Constant.modpath projection) (MutInd.label mind) in
        let owner = MutInd.make path (MutInd.canonical mind), packet in
        match index with Some i -> (), Some (owner, i) | None -> raise No_clause)),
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
