(* Elpi's ordinary record-decl has only assumption fields. A constructor
   telescope can also carry Rocq local definitions for computed parent views. *)
open Names
module Conversion = Elpi.API.Conversion
module ContextualConversion = Elpi.API.ContextualConversion
module Rocq = Elpi_plugin.Rocq_elpi_HOAS


(* Read the closed term from Elpi without discarding local definitions.
   The conversion is only used on the input side of the builtin. *)
let telescope = ContextualConversion.{
  ty = Conversion.TyName "term";
  pp_doc = (fun fmt () -> Format.pp_print_string fmt "Field telescope");
  pp = (fun fmt _ -> Format.pp_print_string fmt "Field telescope");
  constants = [];
  readback = Rocq.lp2constr_closed;
  embed = (fun ~depth:_ _ _ _ _ -> invalid_arg "input-only field telescope");
}

(* Native packed fields are produced from a telescope, not parsed
   identifiers. Use the written record name as their declaration anchor,
   or the enclosing command for a record without a written name. This is
   metadata only: native elaboration still receives the original AST. *)
let dump_record kind {Record.Ast.name; idbuild; cfs} =
  let anchor = match name.CAst.loc with
    | Some _ -> name.CAst.loc
    | None -> Loc.get_current_command_loc () in
  let for_glob node = match node.CAst.loc with
    | Some _ -> node
    | None -> CAst.make ?loc:anchor node.CAst.v in
  Dumpglob.dump_definition (for_glob name) false kind;
  Dumpglob.dump_definition (for_glob idbuild) false "constr";
  List.iter (fun (field, _, _) -> match field with
    | Vernacexpr.AssumExpr (n, _, _) | Vernacexpr.DefExpr (n, _, _, _) ->
      Dumpglob.dump_constraint (for_glob n) false "proj") cfs

(* Run Rocq's record preprocessing for both written Classes and
   generated Records. Return the declared inductive so Elpi can read its
   final shape. *)
let declare_native ~atts kind decl =
  let tag = match kind with Vernacexpr.Class _ -> "class" | _ -> "rec" in
  let open Vernacexpr in
  let open Vernacentries.Preprocessed_Mind_decl in
  match Vernacentries.preprocess_inductive_decl ~atts kind [decl] with
  | Record { flags; udecl; kind; records; _ } ->
    if Dumpglob.dump () then List.iter (dump_record tag) records;
    (* rocq-prover/rocq#22761: on Rocq 9.3, Section discharge can
       misindex a primitive projection when the parameter telescope has a let.
       Keep the local parent views, but use ordinary projections in this case. *)
    let has_defined_parameter record =
      List.exists (function
        | Constrexpr.CLocalDef _ -> true
        | _ -> false) record.Record.Ast.binders in
    let primitive_proj =
      not (Lib.sections_are_opened () && List.exists has_defined_parameter records) in
    (match Record.definition_structure ~flags udecl kind ~primitive_proj records with
     | [GlobRef.IndRef i] -> i
     | _ -> CErrors.anomaly Pp.(str "Expected one record declaration."))
  | Inductive _ -> CErrors.anomaly Pp.(str "Expected a record declaration.")

(* Decode header lambdas as context, products as stored fields and lets
   as computed fields. Only stored fields contribute constructor
   arguments. *)
let declare ~scoped_term name sigma telescope =
  let open Vernacexpr in
  (* Re-elaborate the selected fields under the written header of the
     declared structure; a generated record has no written header. *)
  let name, universes, binders = match Option.map (fun p -> p.Syntax.header) !Syntax.current with
    | Some ((id, universes), binders) when Id.to_string id.CAst.v = name ->
      id, universes, binders
    | _ -> CAst.make (Id.of_string name), None, [] in
  let constructor = CAst.map (Nameops.add_prefix "Make") name in
  let field_flags = { rfu_attrs = []; rfu_coercion = NoCoercion;
    rfu_instance = NoInstance; rfu_priority = None; rfu_notation = [] } in
  let rec fields env t = match EConstr.kind sigma t with
    | Constr.Lambda (n, ty, rest) ->
      fields (EConstr.push_rel (LocalAssum (n, ty)) env) rest
    | Constr.Prod (n, ty, rest) ->
      let f = AssumExpr (CAst.make n.binder_name, [], scoped_term env sigma ty) in
      (f, field_flags) :: fields (EConstr.push_rel (LocalAssum (n, ty)) env) rest
    | Constr.LetIn (n, v, ty, rest) ->
      let f = DefExpr (CAst.make n.binder_name, [],
        scoped_term env sigma v, Some (scoped_term env sigma ty)) in
      (f, field_flags) :: fields (EConstr.push_rel (LocalDef (n, v, ty)) env) rest
    | Constr.Sort _ -> []
    | _ -> CErrors.anomaly Pp.(str "Invalid Minks field telescope.") in
  let decl = ((NoCoercion, (name, universes)), (binders, None), None,
    RecordDecl (Some constructor, fields (Global.env ()) telescope,
      Some (CAst.make (Id.of_string "child")))), [] in
  let poly = CAst.make ("universes", Attributes.VernacFlagList
    [CAst.make ("polymorphic", Attributes.VernacFlagEmpty)]) in
  declare_native ~atts:[poly] Vernacexpr.Record decl

(* Keep constructor order when aligning the record with Elpi's layout. A
   missing projection for a stored field would shift every later key. *)
let stored_projections ind =
  let record = Structures.Structure.find (Global.env ()) ind in
  List.filter_map (fun p ->
    if p.Structures.Structure.proj_true then
      match p.proj_body with
      | Some c ->
        (* The structure table is keyed up to module aliasing. Keep the
           requested record path when returning its sibling projections. *)
        let path = MutInd.modpath (fst ind) in
        let c = Constant.make (KerName.make path (Constant.label c)) (Constant.canonical c) in
        Some (GlobRef.ConstRef c)
      | None -> CErrors.user_err Pp.(str "Missing component projection " ++ Name.print p.proj_name)
    else None
  ) record.projections
