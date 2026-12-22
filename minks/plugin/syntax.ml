
type binder =
  | Base of string
  | Reference of string
  | Rename of string * string
  | Single of string * string option
  | Batch of string list option * string list option

let binder =
  let open Elpi.API in
  let open AlgebraicData in
  let name = BuiltInData.string in
  let names = Elpi.Builtin.option (BuiltInData.list name) in
  declare {
    ty = TyName "slot-binder"; doc = "Parsed structure field binder.";
    pp = (fun fmt -> function
      | Base k -> Format.fprintf fmt "over %s" k
      | Reference k -> Format.pp_print_string fmt k
      | Rename (key, name) -> Format.fprintf fmt "%s as %s" key name
      | Single (key, _) -> Format.pp_print_string fmt key
      | Batch _ -> Format.pp_print_string fmt "field batch");
    constructors = [
      K ("base-key", "", A(name,N), B (fun k -> Base k),
        M (fun ~ok ~ko -> function Base k -> ok k | _ -> ko ()));
      K ("key-ref", "", A(name,N), B (fun k -> Reference k),
        M (fun ~ok ~ko -> function Reference k -> ok k | _ -> ko ()));
      K ("renamed-keys", "", A(name,A(name,N)), B (fun k n -> Rename (k,n)),
        M (fun ~ok ~ko -> function Rename (k,n) -> ok k n | _ -> ko ()));
      K ("single", "", A(name,A(Elpi.Builtin.option name,N)), B (fun k n -> Single (k,n)),
        M (fun ~ok ~ko -> function Single (k,n) -> ok k n | _ -> ko ()));
      K ("batch", "", A(names,A(names,N)), B (fun ks ns -> Batch (ks,ns)),
        M (fun ~ok ~ko -> function Batch (ks,ns) -> ok ks ns | _ -> ko ()));
    ];
  } |> ContextualConversion.(!<)

type parent_arguments =
  | Regular of (Constrexpr.constr_expr * Constrexpr.explicitation CAst.t option) list
  | Explicit of Constrexpr.constr_expr list

(* The declaration a Minks command is processing, read by builtins while
   its Elpi program runs. A Struct supplies its header syntax for the
   native record, its field binders and exports, and its parent and mixin
   inputs; a Mixin its written parents and the native class declaration. *)
type pending = {
  header : (Names.lident * Constrexpr.cumul_univ_decl_expr option) * Constrexpr.local_binder_expr list;
  layout : (binder * string list option) list * (string * string list option) list;
  inputs : Constrexpr.constr_expr list;
  parents : (Names.GlobRef.t * Constrexpr.instance_expr option * parent_arguments) list;
  on_record : Names.inductive -> unit;
  declare_class : Constrexpr.local_binder_expr list -> Names.inductive;
}

let error message = CErrors.user_err (Pp.str message)

let empty = {
  header = ((CAst.make (Names.Id.of_string "_"), None), []);
  layout = [], [];
  inputs = []; parents = [];
  on_record = ignore;
  declare_class = fun _ -> error "Use Minks.Mixin to declare a mixin.";
}

let current : pending option ref = ref None
(* Expose the original syntax only during this command. Restore any
   enclosing declaration even if elaboration fails. *)
let with_pending value f = Flags.with_modified_ref current (fun _ -> Some value) f ()

let pending () = match !current with
  | Some p -> p
  | None -> error "Use Minks.Struct or Minks.Mixin to declare a structure or mixin."
