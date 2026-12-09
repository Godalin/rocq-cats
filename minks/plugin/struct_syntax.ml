open Elpi.API

type binder =
  | Rename of string * string
  | Single of string * string option
  | Batch of string list option * string list option

let binder =
  let open AlgebraicData in
  let name = BuiltInData.string in
  let names = Elpi.Builtin.option (BuiltInData.list name) in
  declare {
    ty = TyName "slot-binder"; doc = "Parsed structure field binder.";
    pp = (fun fmt -> function
      | Rename (key, name) -> Format.fprintf fmt "%s as %s" key name
      | Single (key, _) -> Format.pp_print_string fmt key
      | Batch _ -> Format.pp_print_string fmt "field batch");
    constructors = [
      K ("renamed-keys", "", A(name,A(name,N)), B (fun k n -> Rename (k,n)),
        M (fun ~ok ~ko -> function Rename (k,n) -> ok k n | _ -> ko ()));
      K ("single", "", A(name,A(Elpi.Builtin.option name,N)), B (fun k n -> Single (k,n)),
        M (fun ~ok ~ko -> function Single (k,n) -> ok k n | _ -> ko ()));
      K ("batch", "", A(names,A(names,N)), B (fun ks ns -> Batch (ks,ns)),
        M (fun ~ok ~ko -> function Batch (ks,ns) -> ok ks ns | _ -> ko ()));
    ];
  } |> ContextualConversion.(!<)

type declaration = (binder * string list option) list * (string * string list option) list
let current : declaration option ref = ref None
