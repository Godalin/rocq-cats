(* A query has one input and one named result in its own Rocq state. *)
let symbol = Elpi.API.RawData.Constants.declare_global_symbol

let error msg = CErrors.user_err (Pp.str msg)

(* Embed the input in a fresh execution of the named command. Logical
   failure lets the caller try another rule. An exhausted query must
   report its error instead of silently changing inference. *)
let run command predicate conversion input =
  let open Elpi.API in
  let module Vernac = Elpi_plugin.Rocq_elpi_vernacular in
  let loc = Option.default (Loc.make_loc (0, 0)) (Loc.get_current_command_loc ()) in
  let program = match Vernac.Interp.get_and_compile ~loc ["minks"; command] with
    | Some (program, _) -> program
    | None -> error ("Missing Minks program: " ^ command) in
  let query state =
    let state = State.set Elpi_plugin.Rocq_elpi_builtins.base state (Some program) in
    let state, input, goals = conversion.Conversion.embed ~depth:0 state input in
    let state, output = FlexibleData.Elpi.make ~name:"Result" state in
    let result = RawData.mkUnifVar output ~args:[] state in
    state, RawData.mkAppGlobal predicate input [result], goals in
  match Vernac.Interp.run ~loc program (Vernac.Fun query) with
  | Execute.Success solution -> Some solution
  | Execute.Failure -> None
  | Execute.NoMoreSteps -> error "Elpi step limit reached in Minks."
