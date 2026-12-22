(* Register the Rocq bridge before installing the command grammar. *)
open Names

let error_text e = Pp.string_of_ppcmds (CErrors.print e)

(* Install the conversions and host operations used by the Elpi
   programs. The grammar calls this once when the plugin loads. *)
let register () =
  let open Replay in
  let open Elpi.API in
  let open BuiltInPredicate in
  let module Rocq = Elpi_plugin.Rocq_elpi_HOAS in
  let pair = Elpi.Builtin.pair and list = BuiltInData.list in
  let key_id = pair Rocq.gref BuiltInData.string in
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
  (* Read metadata of a closed module: the module of the input reference,
     or the module given with the key. *)
  let scoped name input output doc predicate path =
    BuiltIn.MLCode (Pred (name, In (input, "Input", Out (BuiltInData.poly output, "Result",
      Full (global, doc))), (fun x _ ~depth _ _ state ->
        let target = Option.get (State.get Elpi_plugin.Rocq_elpi_builtins.base state) in
        state, ((), Some (in_module (path x) predicate input x ~depth target)), [])),
      BuiltIn.DocAbove) in
  let owner = function
    | GlobRef.ConstRef c -> Constant.modpath c
    | GlobRef.IndRef (m, _) -> MutInd.modpath m
    | _ -> raise No_clause in
  ignore (BuiltIn.declare ~file_name:"minks.projection-search" [
    BuiltIn.MLCode (Pred ("minks.interface-values",
      In (Rocq.gref, "Class", Out (list Rocq.gref, "Direct evidence",
      Easy "Read the active named exact hints for a class.")),
      (fun target _ ~depth:_ -> (), Some (Projections.interface_values target))),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.projection-enabled",
      In (Rocq.gref, "Projection", In (Rocq.gref, "Class",
      Easy "Check that the named projection hint has not been removed.")),
      (fun projection target ~depth:_ ->
        if not (Projections.enabled projection target) then raise No_clause)),
      BuiltIn.DocAbove)]);
  ignore (BuiltIn.declare ~file_name:"minks.combinations" [
    BuiltIn.MLData Syntax.binder;
    BuiltIn.MLCode (Pred ("minks.struct-syntax",
      Out (pair (list (pair Syntax.binder (Elpi.Builtin.option (list BuiltInData.string))))
        (list (pair BuiltInData.string (Elpi.Builtin.option (list BuiltInData.string)))),
        "Field binders and exports", Easy "Read the parsed structure declaration."),
      (fun _ ~depth:_ -> (), Some (Syntax.pending ()).layout)), BuiltIn.DocAbove);
    BuiltIn.MLConstants [local_info_pred; local_view_pred; recheck_pred; local_origin_pred;
      local_entry_pred; owned_key_pred; Packing.forward_pred; Packing.overlap_pred];
    BuiltIn.LPCode {|
      pred minks.recheck-layout i:gref, o:bool.
      pred minks.local-entry i:gref, o:key-entry.
      pred minks.local-origin i:gref, o:key-identity.
      pred minks.local-key-view i:gref, o:key-view.
      pred minks.local-info i:gref, o:module-info.
      pred minks.forward i:(pair gref gref), o:term.
      pred minks.overlap i:(pair gref gref), o:term.
      pred minks.owned-key i:(pair modpath (pair id bool)), o:list gref.
    |};
    BuiltIn.MLCode (Pred ("minks.mixin-parents",
      Out (list Rocq.gref, "Parents", Easy "Read the parents of the mixin being declared."),
      (fun _ ~depth:_ -> (), Some (List.map (fun (r, _, _) -> r) (Syntax.pending ()).parents))), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.parent-values",
      In (BuiltInData.int, "Parent index",
      In (list Elpi.Builtin.bool, "Inherited positions",
      COut (term, "Parent head",
      COut (!>> list term, "Ordinary values",
      Out (Elpi.Builtin.diagnostic, "Diagnostic",
      Full (proof_context, "Elaborate the ordinary arguments of a written parent in context.")))))),
      (fun index witnesses _ _ _ ~depth proof_context _ state ->
        match Elaboration.parent_values proof_context.Rocq.env (Rocq.get_sigma state) index witnesses with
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
        let sigma, values = Elaboration.struct_values proof_context.Rocq.env (Rocq.get_sigma state) in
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
        let binders = Elaboration.inherited_binders proof_context.Rocq.env (Rocq.get_sigma state) telescope witnesses in
        let ind = (Syntax.pending ()).declare_class binders in
        (* Registration reads the declared class afresh, as a new command would. *)
        Rocq.grab_global_env_drop_univs_and_sigma state, ((), Some ind), [])),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.add-record",
      In (BuiltInData.string, "Record name",
      CIn (Records.telescope, "Field telescope",
      Out (Rocq.inductive, "Structure",
      Full (global, "Declare a Rocq record with stored and computed fields.")))),
      (fun name telescope _ ~depth:_ _ _ state ->
        if State.get Elpi_plugin.Rocq_elpi_builtins.tactic_mode state then
          Syntax.error "A packed record must be declared by a command.";
        let ind = Records.declare ~scoped_term:Elaboration.scoped_term name (Rocq.get_sigma state) telescope in
        (Syntax.pending ()).on_record ind;
        Rocq.grab_global_env ~uctx:Univ.ContextSet.empty state, ((), Some ind), [])),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.header-kinds",
      In (Rocq.inductive, "Record", Out (list Rocq.implicit_kind, "Ordinary binder kinds",
      Easy "Read the binding kinds in the current Rocq header.")),
      (fun ind _ ~depth:_ -> (), Some (Descriptors.header_kinds ind))), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.describe-entry",
      In (entry, "Registered field", COut (description, "Current component description",
      Full (global, "Read the checked field type, closed over its header and dependencies."))),
      (fun stored _ ~depth _ _ state ->
        let sigma, desc = Descriptors.descriptor (Global.env ()) (Rocq.get_sigma state) stored in
        let state, goals = Rocq.set_current_sigma ~depth state sigma in
        state, ((), Some desc), goals)), BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.check-key",
      In (BuiltInData.string, "Key", In (entry, "First declaration", In (entry, "Current declaration",
      Easy "Compare checked native telescopes under their registered component identities."))),
      (fun name old current ~depth:_ ->
        Descriptors.check name old current)),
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
      In (Rocq.inductive, "Source structure",
      In (Rocq.gref, "Packed projection",
      In (Rocq.gref, "Target class",
      In (Elpi.Builtin.bool, "Guard residual goals",
      Easy "Index a direct candidate and optionally enable its guarded fallback.")))),
      (fun owner projection target guarded ~depth:_ ->
        Projections.register owner (Globnames.destConstRef projection) target guarded)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.guard-fields",
      In (list Rocq.gref, "Stored component projections",
      Easy "Route named field hints through the guarded fallback."),
      (fun fields ~depth:_ -> Projections.cut fields None)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.packing",
      In (Rocq.gref, "Packer",
      In (list (pair Rocq.gref Rocq.gref), "Copied projections",
      Easy "Add projection patterns to the Minks fallback hook.")),
      (fun pack patterns ~depth:_ -> Packing.register pack patterns)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.packing-layout",
      In (Rocq.gref, "Constructor",
      In (Rocq.gref, "Primary base projection",
      In (list Rocq.gref, "Stored projections",
      In (list Rocq.gref, "Resolved key origins",
      Easy "Index the structure for packing at unification time.")))),
      (fun ctor base fields keys ~depth:_ -> Packing.layout ctor base fields keys)),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.packing-rules",
      In (Rocq.gref, "Child projection",
      Out (list (pair (Elpi.Builtin.option Rocq.gref) Rocq.gref), "Parent patterns and packers",
      Easy "Read the active packing rules for one projection.")),
      (fun field _ ~depth:_ ->
        (), Some (Packing.rules_for (Global.env ()) (Globnames.destConstRef field)))),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.cut-assembly",
      In (BuiltInData.list Rocq.gref, "Component projections",
      In (Rocq.gref, "Interface constructor or extraction",
      Easy "Cut a projection followed by its own assembly or extraction.")),
      (fun projections source ~depth:_ -> Projections.cut projections (Some source))),
      BuiltIn.DocAbove);
    BuiltIn.MLCode (Pred ("minks.print-key-reports",
      In (BuiltInData.string, "Inspected name",
      In (Elpi.Builtin.bool, "Qualify named keys",
      In (list (pair entry (pair (list Rocq.gref) (list Rocq.gref))),
          "Origins with their alias and projection paths",
      Easy "Print each selected key's paths and checked Rocq telescope."))),
      (fun name qualify groups ~depth:_ -> Descriptors.print_reports name qualify groups)),
      BuiltIn.DocAbove);
    scoped "minks.scoped-key-view" Rocq.gref "key-view"
      "Read the backing structure and field of a minimal view." local_view_pred owner;
    scoped "minks.scoped-entry" Rocq.gref "key-entry"
      "Read the first declaration of a stored projection's component." local_entry_pred owner;
    scoped "minks.scoped-origin" Rocq.gref "key-identity"
      "Read the origin projection and original key of a stored projection." local_origin_pred owner;
    scoped "minks.scoped-key" (pair Rocq.modpath (pair BuiltInData.string Elpi.Builtin.bool)) "list gref"
      "Find key declarations and optionally aliases in a closed module." owned_key_pred fst;
    scoped "minks.scoped-info" Rocq.gref "module-info"
      "Read the metadata of a structure from its defining module." local_info_pred owner;
    BuiltIn.MLCode (Pred ("minks.stored-slot",
      In (Rocq.gref, "Projection", Out (pair Rocq.inductive BuiltInData.int, "Record and stored-field index",
      Easy "Locate a constructor field, excluding computed projections.")),
      (fun p _ ~depth:_ ->
        let env = Global.env () in
        let projection = match p with GlobRef.ConstRef c -> c | _ -> raise No_clause in
        let record = try Structures.Structure.find_from_projection env projection with Not_found -> raise No_clause in
        let index = List.find_index (Environ.QGlobRef.equal env p)
          (Records.stored_projections record.name) in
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
        (), Some (Records.stored_projections ind))),
      BuiltIn.DocAbove);
  ])
