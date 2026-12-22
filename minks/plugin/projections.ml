open Names
module Option = Stdlib.Option
module Index = Environ.QGlobRef.Map
module Sources = Environ.QInd.Map

type candidate = { projection : Constant.t; owner : inductive; guarded : bool }
type bucket = { all : candidate list; direct : candidate list Sources.t }

(* The newest registration comes first. Resolve registers a record's
   fields in reverse order. Reopening a module must not add a second
   attempt for the same projection. *)
let buckets = Summary.ref ~name:"minks-projections" Index.empty

let by_source env owner bucket =
  Option.value ~default:[] (Sources.find_opt env owner bucket.direct)

let cache ({projection; owner; _} as candidate, target) =
  let env = Global.env () in
  let bucket = Option.value ~default:{ all = []; direct = Sources.empty }
    (Index.find_opt env target !buckets) in
  let add xs = candidate :: List.filter (fun c ->
    not (Environ.QConstant.equal env c.projection projection)) xs in
  let direct = Sources.add env owner (add (by_source env owner bucket)) bucket.direct in
  buckets := Index.add env target { all = add bucket.all; direct } !buckets

(* A functor application can change the source, projection and class.
   Section discharge preserves their names. Read the fresh telescope at use. *)
let subst (s, (c, target)) =
  { c with projection = Mod_subst.subst_constant s c.projection;
           owner = Mod_subst.subst_ind s c.owner },
  Globnames.subst_global_reference s target

let entry = Libobject.declare_object
  (Libobject.global_object "MINKS_PROJECTION_HINT" ~cat:Hints.hint_cat
     ~cache ~subst:(Some subst) ~discharge:Option.some)

let register owner projection target guarded =
  Lib.add_leaf (entry ({ projection; owner; guarded }, target))

(* Read only complete stored projections at the head of goal indices.
   Do not unfold a view or instantiate an unknown source to rank hints. *)
let projected_source env sigma arg =
  let head, args = EConstr.decompose_app sigma arg in
  match EConstr.kind sigma head with
  | Proj (p, _, x) when Array.length args = 0 ->
    let p = Environ.projection_repr_constant env (Projection.repr p) in
    Option.map (fun i -> i, x) (Packing.owner env p)
  | Const (p, _) ->
    Option.bind (Packing.owner env p) (fun owner ->
      let n = Structures.Structure.projection_nparams env p in
      if Array.length args = n + 1 then Some (owner, args.(n)) else None)
  | _ -> None

(* Several indices may point to the same pack. Conflicting sources
   keep class order, even if their layouts happen to coincide. *)
let unique_owner env sigma args =
  let rec loop found i =
    if i = Array.length args then Option.map fst found else
    match projected_source env sigma args.(i) with
    | None -> loop found (i + 1)
    | Some (owner, x) as current ->
      match found with
      | None when EConstr.isEvar sigma x || EConstr.isMeta sigma x -> None
      | None -> loop current (i + 1)
      | Some (other, y) when Environ.QInd.equal env owner other
                            && EConstr.eq_constr sigma x y -> loop found (i + 1)
      | _ -> None
  in loop None 0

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
    let rec visit skip = function
      | [] -> Tacticals.tclFAIL (Pp.mt ())
      | c :: rest when (fallback && not c.guarded) || skip c -> visit skip rest
      | c :: rest -> Proofview.tclOR (invoke c.projection) (fun _ -> visit skip rest)
    in
    let try_all = visit (fun _ -> false) in
    let search bucket args =
      let owner = if fallback then None else unique_owner env sigma args in
      match owner with
      | None -> try_all bucket.all
      | Some ind ->
        match by_source env ind bucket with
        | [] -> try_all bucket.all
        | local ->
          (* Defer the class-wide scan until the local choices run out. *)
          Proofview.tclOR (try_all local) (fun _ ->
            visit (fun c -> Environ.QInd.equal env ind c.owner) bucket.all)
    in
    match Hints.decompose_app_bound env sigma (Proofview.Goal.concl gl) with
    | exception Hints.Bound -> try_all []
    | target, args ->
      match Index.find_opt env target !buckets with
      | None -> try_all []
      | Some bucket -> search bucket args)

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

let class_hints target =
  let db = Hints.searchtable_map Class_tactics.typeclasses_db in
  Hints.Hint_db.map_all (Global.env ()) ~secvars:Id.Pred.full target db

(* Hint Extern has no name of its own. Respect a client's Remove Hints on
   the projection by checking its ordinary entry in the active hint DB. *)
let enabled projection target =
  let env = Global.env () in
  class_hints target
  |> List.exists (fun hint -> match Hints.FullHint.name hint with
       | Some ref -> Environ.QGlobRef.equal env ref projection
       | None -> false)

(* Elpi's TC database lists instances without distinguishing exact
   evidence from rules with premises. Read Rocq's active hints directly
   so extracting a field never applies those rules outside Hint Cut. *)
let interface_values target =
  class_hints target
  |> List.filter_map (fun h -> match Hints.FullHint.repr h with
       | Hints.Give_exact _ -> Hints.FullHint.name h
       | _ -> None)
