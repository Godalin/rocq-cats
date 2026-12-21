open Names
open Constrexpr

open Syntax

(* Retain the universe instance and the distinction between ordinary
   application and @ until the planner supplies the witness mask. *)
let read_parent parent =
  match parent.CAst.v with
  | CRef (name, instance) -> name, instance, Regular []
  | CApp ({ CAst.v = CRef (name, instance); _ }, args) -> name, instance, Regular args
  | CAppExpl ((name, instance), args) -> name, instance, Explicit args
  | _ -> error "Expected a parent mixin applied to its ordinary parameters."

let qualify reference = Libnames.qualid_of_path (Nametab.path_of_global reference)

let application reference instance args =
  CAst.make (CAppExpl ((qualify reference, instance), args))

(* Separate named inputs from positional ones. An empty status list
   makes every ordinary position explicit for @. *)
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

(* Consume exactly one ordinary binder. Requiring a written input still
   lets Rocq solve a supplied hole in the full parent application. *)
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

(* Arrange the written arguments of a parent in its declaration order. A
   Mixin parent marks its witness positions, which become holes for the
   planner; a Struct parent takes only ordinary inputs. *)
let parent_arguments reference args mask =
  let env = Global.env () in
  let ty, _ = Typeops.type_of_global_in_context env reference in
  let positional, named, statuses = read_arguments reference args in
  let rec collect env ty mask statuses positional named =
    match Constr.kind (Reduction.whd_all env ty), mask with
    | Prod (ann, domain, body), (None | Some (_ :: _)) ->
      let witness, mask = match mask with Some (w :: m) -> w, Some m | _ -> false, None in
      let status, statuses = match statuses with [] -> None, [] | s :: ss -> s, ss in
      let arg, positional, named =
        if witness then CAst.make (CHole None), positional, named
        else take_argument (Impargs.binding_kind_of_status status) ann positional named in
      let env = Environ.push_rel (Context.Rel.Declaration.LocalAssum (ann, domain)) env in
      arg :: collect env body mask statuses positional named
    | _, (None | Some []) when positional = [] && named = [] -> []
    | _ -> error "Unexpected or repeated ordinary argument in extends." in
  collect env ty mask statuses positional named

let struct_arguments qid args = parent_arguments (Nametab.global qid) args None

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
    sigma (pending ()).inputs

(* Elaborate the ordinary arguments of a written parent in the current Elpi
   context: the header and the inherited binders planned so far. Inherited
   positions are holes; the planner selects their components. *)
let parent_values env sigma index witnesses =
  let reference, instance, args = List.nth (pending ()).parents index in
  let args = parent_arguments reference args (Some witnesses) in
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
