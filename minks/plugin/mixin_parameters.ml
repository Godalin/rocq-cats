open Names
open Constrexpr

let error message = CErrors.user_err (Pp.str message)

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

let application reference instance args =
  CAst.make (CAppExpl ((qualify reference, instance), args))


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

(* The mixin being declared: its parents as written, and the native class
   declaration that receives the planned inherited binders. *)
let parents = ref []
let declare_class = ref None

let with_pending written declare f =
  Flags.with_modified_ref parents (fun _ -> written)
    (Flags.with_modified_ref declare_class (fun _ -> Some declare) f) ()

(* The structure being declared: its parent applications and mixin heads. *)
let struct_inputs = ref []

let with_struct_inputs inputs f = Flags.with_modified_ref struct_inputs (fun _ -> inputs) f ()

(* Written inputs are elaborated in the Elpi context, whose evar map
   already holds the header's universe levels. *)
let resolved scope sigma value =
  if Evarutil.has_undefined_evars sigma value then
    error ("Unresolved " ^ scope ^ ".");
  value

(* Elaborate the parent applications and mixin heads of a structure in
   order under its header, threading one evar map through them. *)
let struct_values env sigma =
  List.fold_left_map (fun sigma e ->
    let sigma, value = Constrintern.interp_constr_evars env sigma e in
    sigma, resolved "argument in the scope of this structure" sigma value)
    sigma !struct_inputs

(* Elaborate the ordinary arguments of a written parent in the current Elpi
   context: the header and the inherited binders planned so far. Inherited
   positions are holes; the planner selects their components. *)
let parent_values env sigma index witnesses =
  let reference, instance, args = List.nth !parents index in
  let positional, named, implicits = read_arguments reference args in
  let ty, _ = Typeops.type_of_global_in_context (Global.env ()) reference in
  let rec collect ty witnesses kinds positional named =
    match witnesses, Constr.kind ty with
    | _, LetIn (_, v, _, body) -> collect (Vars.subst1 v body) witnesses kinds positional named
    | witness :: rest, Prod (ann, _, body) ->
      let kind, kinds = match kinds with [] -> None, [] | k :: ks -> k, ks in
      let arg, positional, named =
        if witness then CAst.make (CHole None), positional, named
        else take_argument (Impargs.binding_kind_of_status kind) ann positional named in
      arg :: collect body rest kinds positional named
    | [], Sort _ when positional = [] && named = [] -> []
    | _ -> error "Unexpected or repeated ordinary argument in extends." in
  let args = collect ty witnesses implicits positional named in
  let sigma, checked = Constrintern.interp_type_evars env sigma
      (application reference instance args) in
  let head, values = EConstr.decompose_app_list sigma checked in
  let values = List.concat (List.map2 (fun witness value ->
    if witness then [] else [resolved "ordinary argument in the scope of this parent" sigma value]) witnesses values) in
  sigma, head, values

(* The planned binders follow the written header: witnesses are
   generalized maximal implicits, ordinary export fields explicit, and
   parent views local definitions. *)
let inherited_binders env sigma telescope witnesses =
  let open Context.Rel.Declaration in
  let rec binders env t witnesses = match EConstr.kind sigma t, witnesses with
    | Constr.Prod (n, ty, rest), witness :: witnesses ->
      let kind = if witness then Generalized (Glob_term.MaxImplicit, true)
        else Default Glob_term.Explicit in
      CLocalAssum ([CAst.make n.binder_name], None, kind, scoped_term env sigma ty)
      :: binders (EConstr.push_rel (LocalAssum (n, ty)) env) rest witnesses
    | Constr.LetIn (n, v, ty, rest), _ ->
      CLocalDef (CAst.make n.binder_name, None, scoped_term env sigma v, None)
      :: binders (EConstr.push_rel (LocalDef (n, v, ty)) env) rest witnesses
    | Constr.Sort _, [] -> []
    | _ -> CErrors.anomaly Pp.(str "Invalid inherited mixin telescope.") in
  binders env telescope witnesses

(* Rocq assigns names to anonymous class binders and can generalize several
   ordinary parameters from a single binder. Read that telescope to check
   the header; pass the original binders to the native declaration. *)
let parameter_names universes binders =
  List.iter (function CLocalAssum _ -> ()
    | _ -> error "Expected a parameter binder in the declaration header.") binders;
  let env = Global.env () in
  let sigma, _, _ = Constrintern.interp_cumul_univ_decl_opt env universes in
  let _, context = Constrintern.intern_context env ~bound_univs:(Evd.universe_binders sigma)
      Constrintern.empty_internalization_env binders in
  List.rev_map (fun (name, _, _, _, _) -> name) context


let error_text e = Pp.string_of_ppcmds (CErrors.print e)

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
  let term = ContextualConversion.{
    ty = Conversion.TyName "term";
    pp_doc = (fun fmt () -> Format.pp_print_string fmt "A Rocq term in context");
    pp = (fun fmt _ -> Format.pp_print_string fmt "term");
    readback = Rocq.lp2constr; constants = [];
    embed = (fun ~depth ctx csts state t -> Rocq.constr2lp ~depth ctx csts state t) } in
  let proof_context ~depth hyps constraints state =
    let state, context, _, goals = Rocq.get_current_env_sigma ~depth hyps constraints state in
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
    BuiltIn.MLData Struct_syntax.binder;
    BuiltIn.MLCode (Pred ("minks.struct-syntax",
      Out (pair (list (pair Struct_syntax.binder (Elpi.Builtin.option (list BuiltInData.string))))
        (list (pair BuiltInData.string (Elpi.Builtin.option (list BuiltInData.string)))),
        "Field binders and exports", Easy "Read the parsed structure declaration."),
      (fun _ ~depth:_ -> match !Struct_syntax.current with
        | Some data -> (), Some data | None -> raise No_clause)), BuiltIn.DocAbove);
    BuiltIn.MLConstants [local_info_pred; recheck_pred; local_origin_pred; local_entry_pred; owned_key_pred];
    BuiltIn.LPCode {|
      pred minks.recheck-layout i:gref, o:bool.
      pred minks.local-entry i:gref, o:key-entry.
      pred minks.local-origin i:gref, o:key-identity.
      pred minks.local-info i:gref, o:module-info.
      pred minks.owned-key i:(pair modpath id), o:gref.
    |};
    BuiltIn.MLCode (Pred ("minks.mixin-parents",
      Out (list Rocq.gref, "Parents", Easy "Read the parents of the mixin being declared."),
      (fun _ ~depth:_ -> (), Some (List.map (fun (r, _, _) -> r) !parents))), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.parent-values",
      In (BuiltInData.int, "Parent index",
      In (list Elpi.Builtin.bool, "Inherited positions",
      COut (term, "Parent head",
      COut (!>> list term, "Ordinary values",
      Out (Elpi.Builtin.diagnostic, "Diagnostic",
      Full (proof_context, "Elaborate the ordinary arguments of a written parent in context.")))))),
      (fun index witnesses _ _ _ ~depth proof_context _ state ->
        match parent_values proof_context.Rocq.env (Rocq.get_sigma state) index witnesses with
        | sigma, head, values ->
          let state, goals = Rocq.set_current_sigma ~depth state sigma in
          state, ((((), Some head), Some values), Some Elpi.Builtin.mkOK), goals
        | exception e when CErrors.noncritical e ->
          let message = error_text e in
          state, ((((), None), None), Some (Elpi.Builtin.mkERROR message)), [])),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.struct-inputs",
      COut (!>> list term, "Inputs",
      Full (proof_context, "Elaborate the parent applications and mixin heads of the structure in context.")),
      (fun _ ~depth proof_context _ state ->
        let sigma, values = struct_values proof_context.Rocq.env (Rocq.get_sigma state) in
        let state, goals = Rocq.set_current_sigma ~depth state sigma in
        state, ((), Some values), goals)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.fresh-id",
      In (BuiltInData.string, "Base", In (list BuiltInData.string, "Reserved names",
      Out (BuiltInData.string, "Name", Easy "Rename the base away from the reserved names as Rocq does."))),
      (fun base reserved _ ~depth:_ ->
        let reserved = Id.Set.of_list (List.map Id.of_string reserved) in
        (), Some (Id.to_string (Namegen.next_ident_away (Id.of_string base) reserved)))),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.declare-class",
      CIn (term, "Inherited telescope",
      In (list Elpi.Builtin.bool, "Witness binders",
      Out (Rocq.inductive, "Class",
      Full (proof_context, "Declare the native class with the written header and the planned binders.")))),
      (fun telescope witnesses _ ~depth:_ proof_context _ state ->
        let declare = match !declare_class with
          | Some declare -> declare | None -> error "Use Minks.Mixin to declare a mixin." in
        let binders = inherited_binders proof_context.Rocq.env (Rocq.get_sigma state) telescope witnesses in
        let ind = declare binders in
        (* Registration reads the declared class afresh, as a new command would. *)
        Rocq.grab_global_env_drop_univs_and_sigma state, ((), Some ind), [])),
      BuiltIn.DocAbove);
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
