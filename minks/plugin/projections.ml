open Names
module Option = Stdlib.Option
module Index = Environ.QGlobRef.Map

(* The newest registration comes first. Resolve registers a record's
   fields in reverse order. Reopening a module must not add a second
   attempt for the same projection. *)
let buckets = Summary.ref ~name:"minks-projections" Index.empty

let candidates env target =
  Option.value ~default:[] (Index.find_opt env target !buckets)

let cache (projection, target, guarded) =
  let env = Global.env () in
  let keep (p, _) = not (Environ.QConstant.equal env p projection) in
  let rest = List.filter keep (candidates env target) in
  buckets := Index.add env target ((projection, guarded) :: rest) !buckets

(* A functor application can change both the projection and its class.
   Section discharge preserves their names. Read the fresh telescope at use. *)
let subst (s, (p, t, g)) =
  Mod_subst.subst_constant s p, Globnames.subst_global_reference s t, g

let entry = Libobject.declare_object
  (Libobject.global_object "MINKS_PROJECTION_HINT" ~cat:Hints.hint_cat
     ~cache ~subst:(Some subst) ~discharge:Option.some)

let register projection target guarded =
  Lib.add_leaf (entry (projection, target, guarded))

(* Ltac supplies the Elpi continuation. Give each branch its own fresh
   universe instance and let Proofview roll it back on later failure. *)
let dispatch fallback callback =
  let open Ltac_plugin in
  let callback = match Taccoerce.Value.to_tacvalue callback with
    | Some k -> k
    | None -> CErrors.user_err (Pp.str "Expected a projection tactic.") in
  Proofview.Goal.enter (fun gl ->
    let env = Proofview.Goal.env gl and sigma = Proofview.Goal.sigma gl in
    let invoke p =
      let sigma, term = Evd.fresh_global env sigma (GlobRef.ConstRef p) in
      Proofview.tclTHEN (Proofview.Unsafe.tclEVARS sigma)
        (Tacinterp.Value.apply callback [Tacinterp.Value.of_constr term])
    in
    (* A later dependent goal can require a different field of this class. *)
    let rec visit = function
      | [] -> Tacticals.tclFAIL (Pp.mt ())
      | (_, false) :: rest when fallback -> visit rest
      | (p, _) :: rest -> Proofview.tclOR (invoke p) (fun _ -> visit rest)
    in
    match Hints.decompose_app_bound env sigma (Proofview.Goal.concl gl) with
    | target, _ -> visit (candidates env target)
    | exception Hints.Bound -> visit [])

let declare () =
  let open Ltac_plugin.Tacentries in
  let bind name phase =
    ml_tactic_extend ~plugin:"rocq-minks.plugin" ~name ~local:false
      (MLTyArg MLTyNil) (dispatch phase)
  in
  bind "minks_direct" false;
  bind "minks_fallback" true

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

(* Hint Extern has no name of its own. Respect a client's Remove Hints on
   the projection by checking its ordinary entry in the active hint DB. *)
let enabled projection target =
  let env = Global.env () in
  let db = Hints.searchtable_map Class_tactics.typeclasses_db in
  Hints.Hint_db.map_all env ~secvars:Id.Pred.full target db
  |> List.exists (fun hint -> match Hints.FullHint.name hint with
       | Some ref -> Environ.QGlobRef.equal env ref projection
       | None -> false)
