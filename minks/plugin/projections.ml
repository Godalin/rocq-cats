open Names

(* Rocq-Elpi can register instances, but not pattern-indexed external hints.
   Store the projection as a global tactic argument so module substitution
   acts on the reference rather than looking up its printed name at runtime. *)
let install (projection, target, guarded) =
  let env = Global.env () in
  let signature = (Environ.lookup_constant projection env).const_type in
  let _, result = Term.decompose_prod_decls signature in
  let _, indices = Constr.decompose_app result in
  let head = Pattern.PRef target in
  let pattern = match indices with
    | [||] -> head
    | _ -> Pattern.PApp (head, Array.make (Array.length indices) (Pattern.PMeta None)) in
  let open Ltac_plugin.Tacexpr in
  let add priority name =
    let tactic = Ltac_plugin.Tacenv.locate_tactic
        (Libnames.qualid_of_string ("Minks.Search." ^ name)) in
    let term = DAst.make (Glob_term.GRef (GlobRef.ConstRef projection, None)) in
    let arg = ConstrMayEval (ConstrTerm (term, None)) in
    let call = TacCall (CAst.make (Locus.ArgArg (None, tactic), [arg])) in
    let body = Gentactic.Glb (Ltac_plugin.Tacarg.wit_ltac, CAst.make (TacArg call)) in
    let info = Typeclasses.{hint_priority = Some priority; hint_pattern = Some (Id.Set.empty, pattern)} in
    let locality = if Lib.sections_are_opened () then Hints.Local else Hints.Export in
    Hints.add_hints ~locality [Class_tactics.typeclasses_db] (Hints.HintsExternEntry (info, body))
  in
  add 1 "minks_project";
  if guarded then add 4 "minks_progress"

(* Cut either the unguarded projection itself or a projection followed
   by assembly. The named entry remains available for Remove Hints. *)
let cut projections next =
  let open Hints in
  let fields = List.fold_left (fun path p ->
    PathOr (path, PathAtom (PathHints [p]))) PathEmpty projections in
  let suffix = match next with
    | None -> fields
    | Some source -> PathSeq (fields, PathAtom (PathHints [source])) in
  let path = PathSeq (PathStar (PathAtom PathAny), suffix) in
  add_hints ~locality:Export [Class_tactics.typeclasses_db] (HintsCutEntry path)

(* External hints can only be local inside a Section. Rebuild the hint
   against the discharged projection and its generalized result indices. *)
let replay =
  let obj = Libobject.local_object "MINKS_PROJECTION_HINT"
      ~cache:ignore ~discharge:(fun entry -> Some entry) in
  Libobject.declare_object {obj with rebuild_function = fun entry -> install entry; entry}

(* Install the hint immediately for use inside the current Section. Keep
   the original references for rebuilding it at End. *)
let register projection target guarded =
  let entry = projection, target, guarded in
  install entry;
  if Lib.sections_are_opened () then Lib.add_leaf (replay entry)

(* Hint Extern has no name of its own. Respect a client's Remove Hints on
   the projection by checking its ordinary entry in the active hint DB. *)
let enabled projection target =
  let env = Global.env () in
  let db = Hints.searchtable_map Class_tactics.typeclasses_db in
  Hints.Hint_db.map_all env ~secvars:Id.Pred.full target db
  |> List.exists (fun hint -> match Hints.FullHint.name hint with
       | Some ref -> Environ.QGlobRef.equal env ref projection
       | None -> false)
