open Names

let error message = CErrors.user_err (Pp.str message)

let local_view_pred = Query.symbol "minks.local-key-view"
let local_info_pred = Query.symbol "minks.local-info"
let local_origin_pred = Query.symbol "minks.local-origin"
let recheck_pred = Query.symbol "minks.recheck-layout"
let local_entry_pred = Query.symbol "minks.local-entry"
let owned_key_pred = Query.symbol "minks.owned-key"

(* Regular clauses participate in module substitution. Query a closed
   module in a snapshot so qualified access never opens names in the caller. *)
let query_in_module ?(filter=Libobject.unfiltered) path predicate conversion input =
  Vernacstate.System.protect (fun () ->
    Declaremods.Interp.import_module filter ~export:Lib.Import path;
    Query.run "mixin" predicate conversion input) ()

(* Relocate the qualified result into the calling Elpi runtime at its
   current binder depth. A lookup miss allows another metadata clause. *)
let in_module path predicate conversion input ~depth target =
  let open Elpi.API in
  (* Open modules already contribute their clauses to the running program.
     Only finished modules have a separate environment to consult. *)
  (try ignore (Environ.lookup_module path (Global.env ()))
   with Not_found -> raise BuiltInPredicate.No_clause);
  match query_in_module path predicate conversion input with
  | None -> raise BuiltInPredicate.No_clause
  | Some solution ->
    match solution.relocate_assignment_to_runtime ~target ~depth "Result" with
    | Ok term -> term
    | Error msg -> error ("Could not read qualified Minks metadata: " ^ msg)

(* Rocq substitutes references when a module functor is applied. A replay
   token names the declaration only: the descriptor lives in the Elpi DB. *)
let validate_substitution ind =
  let input = GlobRef.IndRef ind in
  (* Layout replay can precede the target record of a later view in
     this functor. Leave Canonical registration to Rocq's normal import. *)
  let filter = Libobject.make_filter ~finite:false [CAst.make "canonicals"] in
  match query_in_module ~filter (MutInd.modpath (fst ind)) recheck_pred
          Elpi_plugin.Rocq_elpi_HOAS.gref input with
  | Some _ -> ()
  | None -> error "Missing substituted Minks component layout."

(* Track owners on load. Only a substitution that changed the inductive
   path requires a fresh compatibility check. *)
let replay_keys =
  let obj = Libobject.superglobal_object "MINKS-CHECK-LAYOUT" ~cache:(fun (ind, changed) ->
      if changed then validate_substitution ind;
      Packing.track ind)
    ~discharge:(fun token -> Some token)
    ~subst:(Some (fun (subst, (ind, changed)) ->
      let next = Mod_subst.subst_ind subst ind in
      next, changed || not (Ind.UserOrd.equal next ind))) in
  Libobject.declare_object obj
