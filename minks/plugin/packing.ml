open Names
open Structures
module Index = Environ.QConstant.Map
module Option = Stdlib.Option

(* Native canonical registration covers a whole definition. Elpi selects
   the projection pairs and the layouts here; Rocq's unification hook
   also has the subject of a primitive projection, unlike the Elpi hook. *)
type layout = {
  ctor : GlobRef.t;
  base : Constant.t;
  keys : Constant.t list option;
}
type registration =
  | Extension of GlobRef.t * (Constant.t * Constant.t) list
  | Layout of layout * Constant.t list

type rules = { exact : GlobRef.t Index.t; layout : layout option }
let empty = { exact = Index.empty; layout = None }
let name = "minks-packing"
let rules = Summary.ref ~name Index.empty

let lookup env field = Option.value ~default:empty (Index.find_opt env field !rules)
let ( let* ) = Option.bind

(* Keep only the owner and stored arity for the cheap rejection of
   unrelated equations. Forward lookup also works on qualified names. *)
let owners = Summary.ref ~name:"minks-fields" Index.empty
let owner env p = Option.map fst (Index.find_opt env p !owners)

let activate () =
  if not (List.mem name !Evarconv.active_hooks) then Evarconv.activate_hook ~name

(* Index every stored projection on Require. Qualified forward lookup
   needs its owner even when the module's reverse rules are not
   imported. *)
let track ind =
  activate ();
  let env = Global.env () in
  let fields = Records.stored_projections ind in
  let shape = ind, List.length fields in
  List.iter (fun p ->
    owners := Index.add env (Globnames.destConstRef p) shape !owners) fields

(* Merge imported patterns by target field. An exact rule is indexed a
   second time by the projection on the right of the equation. *)
let cache registration =
  let env = Global.env () in
  activate ();
  let update p f =
    rules := Index.add env p (f (lookup env p)) !rules in
  match registration with
  | Extension (pack, pairs) ->
    List.iter (fun (p,q) ->
      update p (fun r -> { r with exact = Index.add env q pack r.exact })) pairs
  | Layout (layout, fields) ->
    List.iter (fun p -> update p (fun r -> { r with layout = Some layout })) fields

(* Substitute both sides of every pair together with the packer when
   applying a module functor. *)
let subst (s, registration) =
  let sub = Mod_subst.subst_constant s in
  let global = Globnames.subst_global_reference s in
  match registration with
  | Extension (p, pairs) ->
    Extension (global p, List.map (fun (p,q) -> sub p, sub q) pairs)
  | Layout ({ctor; base; keys}, fields) ->
    (* A substituted formal origin may itself be a reused key. Leave
       resolution of the new origin chain to Elpi in that case. *)
    let unchanged k = Constant.UserOrd.equal k (sub k) in
    let keys = match keys with
      | Some ks when List.for_all unchanged ks -> keys
      | _ -> None in
    Layout ({ ctor = global ctor; base = sub base; keys }, List.map sub fields)

let entry = Libobject.declare_object
  (Libobject.global_object "MINKS_PACKING" ~cache ~subst:(Some subst)
     ~discharge:Option.some)

let register pack patterns =
  let c = Globnames.destConstRef in
  Lib.add_leaf (entry (Extension (pack, List.map (fun (p,q) -> c p, c q) patterns)))

let layout ctor base fields keys =
  let c = Globnames.destConstRef in
  let layout = { ctor; base = c base; keys = Some (List.map c keys) } in
  Lib.add_leaf (entry (Layout (layout, List.map c fields)))

(* Only the primary base equation can recover a pack from a bare value.
   Other fields need evidence about the source layout. *)
let primary env field r =
  match r.layout with
  | Some l when Environ.QConstant.equal env field l.base -> Some l.ctor
  | _ -> None

(* Inspect reports the same static entries used by the hook. *)
let rules_for env field =
  let r = lookup env field in
  let base = Option.fold ~none:[] ~some:(fun c -> [None, c]) (primary env field r) in
  Index.fold (fun p pack acc -> (Some (GlobRef.ConstRef p), pack) :: acc)
    r.exact base

(* Normalize primitive projections and constant heads to the same index
   key. Keep the subject separately for the final argument comparison. *)
let projection env = function
  | ValuePattern.Proj_cs p -> Some (Environ.projection_repr_constant env p)
  | ValuePattern.Const_cs (GlobRef.ConstRef p) -> Some p
  | _ -> None

(* A transparent alias can hide a known projection or a native canonical
   head. Defer to Rocq while beta/delta/zeta reduction changes that head.
   The hook never substitutes the reduced term into the user's problem. *)
let stable_head env sigma head args =
  let ts = Conv_oracle.get_transp_state (Environ.oracle env) in
  let flags = RedFlags.red_add_transparent RedFlags.betadeltazeta ts in
  let exposed, _ = Reductionops.whd_stack_gen flags env sigma
    (EConstr.applist (head, args)) in
  EConstr.eq_constr sigma head exposed

(* Defer to an existing coercion path before attempting to construct a
   new pack. Primitive projections have a dedicated coercion class. *)
let has_forward_path env sigma field head =
  try
    let src = match EConstr.kind sigma head with
    | Constr.Proj (p,_,_) -> Coercionops.CL_PROJ (Projection.repr p)
    | _ -> let c, _, _ = Coercionops.find_class_type env sigma head in c in
    let tgt = ComCoercion.class_of_global (GlobRef.ConstRef field) in
    Coercionops.lookup_path_between_class (src, tgt) <> []
  with Not_found -> false

let class_head env sigma head =
  match EConstr.kind sigma head with
  | Constr.Ind (i, _) -> Typeclasses.is_class env (GlobRef.IndRef i)
  | Constr.Const (c, _) -> Typeclasses.is_class env (GlobRef.ConstRef c)
  | _ -> false

let forward_pred = Query.symbol "minks.forward"
let overlap_pred = Query.symbol "minks.overlap"

(* A closed view depends only on the two projections. Keep the query
   separate from the caller's unresolved universe variables. Instantiate
   named views as Rocq globals and import only the sort context of an
   anonymous term, with the same flexibility as a native solution. *)
let query predicate env sigma field p =
  let open Elpi.API in
  let module R = Elpi_plugin.Rocq_elpi_HOAS in
  let input = GlobRef.ConstRef field, GlobRef.ConstRef p in
  let* answer = Query.run "struct" predicate
      (Elpi.Builtin.pair R.gref R.gref) input in
  let ctx = R.empty_conv_context ~options:(R.default_options ()) answer.state in
  let result = Data.StrMap.find "Result" answer.assignments in
  let state, term, goals = R.lp2constr_closed_ground ~depth:0 ctx
      answer.constraints answer.state result in
  if goals <> [] then None else
  let local = R.get_sigma state in
  match EConstr.kind local term with
  | Constr.Const (c, _) -> Some (Evd.fresh_global env sigma (GlobRef.ConstRef c))
  | _ ->
    let* body = EConstr.to_constr_opt local term in
    let sigma = Evd.merge_sort_context_set Evd.univ_flexible ~src:UState.Internal
        sigma (Evd.sort_context_set local) in
    Some (sigma, EConstr.of_constr body)

(* Every forward view copies every target key. Only reject a known
   omission. Qualified layouts and substituted origins may have no
   local index. Elpi still checks the actual dependent application. *)
let may_cover env field p =
  let keys f = Option.bind (lookup env f).layout (fun l -> l.keys) in
  match keys field, keys p with
  | Some dst, Some src ->
    List.for_all (fun k -> List.exists (Environ.QConstant.equal env k) src) dst
  | _ -> true

(* Only forward views are complete without reverse packing rules. *)
let forward env sigma field (target, size) p =
  match Index.find_opt env p !owners with
  | Some (source, n) when size <= n && not (Environ.QInd.equal env source target)
      && may_cover env field p ->
    query forward_pred env sigma field p
  | _ -> None

(* Reject identical base projections and unequal parameter counts before
   asking Elpi to align keys and check the remaining dependencies. *)
let overlap env sigma field rules p =
  let* dst = rules.layout in
  let* src = (lookup env p).layout in
  if Environ.QConstant.equal env dst.base src.base
     || Structure.projection_nparams env field <> Structure.projection_nparams env p
  then None else query overlap_pred env sigma field p

(* Last resort for a stable head. A class goal or a coercion projection
   may itself be looking for the very structure we would introduce. *)
let bare_base env sigma field rules proj head args =
  let* ctor = primary env field rules in
  let coerced p = Coercionops.coercion_exists (GlobRef.ConstRef p) in
  if Option.fold ~none:false ~some:coerced proj || class_head env sigma head
     || has_forward_path env sigma field head || not (stable_head env sigma head args)
  then None else Some (Evd.fresh_global env sigma ctor)

(* Try an exact parent, a complete forward view, an overlap, then a bare
   base. Restore primitive projection subjects ahead of the argument
   stack so solution sees the same application as the unifier. *)
let select env sigma field owner rules head args =
  let pattern, _, subjects =
    try ValuePattern.of_constr sigma head
    with Constr.DestKO -> ValuePattern.Default_cs, None, [] in
  let proj = projection env pattern in
  let projected =
    let* p = proj in
    match Index.find_opt env p rules.exact with
    | Some pack -> Some (Evd.fresh_global env sigma pack)
    | None ->
      match forward env sigma field owner p with
      | Some _ as view -> view
      | None -> overlap env sigma field rules p in
  let selected = match projected with
    | Some _ -> projected
    | None -> bare_base env sigma field rules proj head args in
  Option.map (fun pack -> pack, subjects @ args) selected

(* Read the packer's current telescope, including discharged parameters. *)
let solution env field ((sigma, constant), actual) =
  let open EConstr in
  let ty = Retyping.get_type_of env sigma constant in
  let expanded = Reductionops.eta_expand env sigma constant ty in
  let binders, record = Reductionops.whd_decompose_lambda env sigma expanded in
  let abstractions_ty = List.rev_map snd binders in
  let nparams = Structure.projection_nparams env field in
  let params, fields = CList.chop nparams (snd (decompose_app_list sigma record)) in
  let body = List.nth fields (Structure.projection_number env field) in
  let _, cvalue_abstraction, components = ValuePattern.of_constr sigma body in
  (* Unlike native defaults, the hook receives the entire argument
     stack for comparison. A flat field takes the whole right side. *)
  let cvalue_arguments = match cvalue_abstraction with
    | Some _ -> List.map (Vars.lift (List.length binders)) actual
    | None -> components in
  if List.length actual <> List.length cvalue_arguments then None
  else Some (sigma, CanonicalSolution.{ constant; abstractions_ty; body;
    nparams; params; cvalue_abstraction; cvalue_arguments })

(* Entry point for a projection equation with an unknown subject. Return
   None to leave unrelated projections and rigid subjects to Rocq. *)
let solve env sigma ((field, _), _, source) (rhs, args) =
  (* Tactic metas can use a complete view. Only evars may introduce
     further goals for missing components. *)
  let evar = EConstr.isEvar sigma source in
  if not (evar || EConstr.isMeta sigma source) then None else
  let* owner = Index.find_opt env field !owners in
  let rules = if evar then lookup env field else empty in
  let head, _ = EConstr.decompose_app sigma (Reductionops.shrink_eta sigma rhs) in
  let* pack = select env sigma field owner rules head args in
  solution env field pack

let () = Evarconv.register_hook ~name solve
