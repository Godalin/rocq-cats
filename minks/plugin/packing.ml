open Names
open Structures
module Index = Environ.QConstant.Map
module Option = Stdlib.Option

(* Native canonical registration covers a whole definition. Elpi selects
   the projection pairs and the layouts here; Rocq's unification hook
   also has the subject of a primitive projection, unlike the Elpi hook. *)
type layout = { ctor : GlobRef.t; base : Constant.t }
type registration =
  | Extension of GlobRef.t * (Constant.t * Constant.t) list
  | Layout of layout * Constant.t list

type rules = { exact : GlobRef.t Index.t; layout : layout option }
let empty = { exact = Index.empty; layout = None }
let name = "minks-packing"
let rules = Summary.ref ~name Index.empty

let lookup env field = Index.find_opt env field !rules
let cache registration =
  let env = Global.env () in
  if not (List.mem name !Evarconv.active_hooks) then Evarconv.activate_hook ~name;
  let update p f =
    let r = Option.value ~default:empty (lookup env p) in
    rules := Index.add env p (f r) !rules in
  match registration with
  | Extension (pack, pairs) ->
    List.iter (fun (p,q) ->
      update p (fun r -> { r with exact = Index.add env q pack r.exact })) pairs
  | Layout (layout, fields) ->
    List.iter (fun p -> update p (fun r -> { r with layout = Some layout })) fields

let subst (s, registration) =
  let sub = Mod_subst.subst_constant s in
  let global = Globnames.subst_global_reference s in
  match registration with
  | Extension (p, pairs) ->
    Extension (global p, List.map (fun (p,q) -> sub p, sub q) pairs)
  | Layout ({ctor; base}, fields) ->
    Layout ({ ctor = global ctor; base = sub base }, List.map sub fields)

let entry = Libobject.declare_object
  (Libobject.global_object "MINKS_PACKING" ~cache ~subst:(Some subst)
     ~discharge:Option.some)

let register pack patterns =
  let c = Globnames.destConstRef in
  Lib.add_leaf (entry (Extension (pack, List.map (fun (p,q) -> c p, c q) patterns)))

let layout ctor base fields =
  let c = Globnames.destConstRef in
  Lib.add_leaf (entry (Layout ({ ctor; base = c base }, List.map c fields)))

let primary env field r =
  match r.layout with
  | Some l when Environ.QConstant.equal env field l.base -> Some l.ctor
  | _ -> None

(* Inspect reports the same static entries used by the hook. *)
let rules_for env field =
  match lookup env field with
  | None -> []
  | Some r ->
    let base = Option.fold ~none:[] ~some:(fun c -> [None, c]) (primary env field r) in
    Index.fold (fun p pack acc -> (Some (GlobRef.ConstRef p), pack) :: acc)
      r.exact base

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

let overlap_pred = Elpi_query.symbol "minks.overlap"

(* Only projection names cross into Elpi. The resulting closed packer
   belongs to this equation, with the universes checked by Rocq. *)
let overlap sigma field p =
  let open Elpi.API in
  let module R = Elpi_plugin.Rocq_elpi_HOAS in
  let input = GlobRef.ConstRef field, GlobRef.ConstRef p in
  let ( let* ) = Option.bind in
  let* answer = Elpi_query.run ~sigma "struct" overlap_pred
      (Elpi.Builtin.pair R.gref R.gref) input in
  let ctx = R.empty_conv_context ~options:(R.default_options ()) answer.state in
  let result = Data.StrMap.find "Result" answer.assignments in
  let state, term, goals = R.lp2constr_closed_ground ~depth:0 ctx
      answer.constraints answer.state result in
  if goals = [] then Some (R.get_sigma state, term) else None

let projected env sigma field rules p =
  match Index.find_opt env p rules.exact with
  | Some pack -> Some (Evd.fresh_global env sigma pack)
  | None ->
    match rules.layout, lookup env p with
    | Some dst, Some { layout = Some src; _ }
      when not (Environ.QConstant.equal env dst.base src.base)
        && Structure.projection_nparams env field = Structure.projection_nparams env p ->
      overlap sigma field p
    | _ -> None

let select env sigma field rules head args =
  let pattern, _, subjects =
    try ValuePattern.of_constr sigma head
    with Constr.DestKO -> ValuePattern.Default_cs, None, [] in
  let proj = projection env pattern in
  let selected = match Option.bind proj (projected env sigma field rules) with
    | Some _ as pack -> pack
    | None ->
      let coerced p = Coercionops.coercion_exists (GlobRef.ConstRef p) in
      match primary env field rules with
      | Some ctor when not (Option.fold ~none:false ~some:coerced proj
          || class_head env sigma head || has_forward_path env sigma field head)
          && stable_head env sigma head args ->
        Some (Evd.fresh_global env sigma ctor)
      | _ -> None in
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

let solve env sigma ((field, _), _, source) (rhs, args) =
  match lookup env field with
  | Some r when EConstr.isEvar sigma source ->
    let head, _ = EConstr.decompose_app sigma (Reductionops.shrink_eta sigma rhs) in
    Option.bind (select env sigma field r head args) (solution env field)
  | _ -> None

let () = Evarconv.register_hook ~name solve
