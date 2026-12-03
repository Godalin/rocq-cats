(* Read Rocq's raw byte ranges, before any documentation processing. *)
let read file =
  In_channel.with_open_bin file In_channel.input_all

let words line =
  String.split_on_char ' ' line |> List.filter ((<>) "")

let () =
  let source = read Sys.argv.(1) in
  let lines = read Sys.argv.(2) |> String.split_on_char '\n' |> List.map words in
  let bytes name range =
    match String.split_on_char ':' range with
    | [first; last] ->
        let first = int_of_string first and last = int_of_string last in
        if first < 0 || last < first || last >= String.length source then
          failwith ("Out-of-bounds glob range for " ^ name);
        String.sub source first (last - first + 1)
    | _ -> failwith ("Invalid glob range for " ^ name) in
  let declaration kind name =
    match List.filter_map (function
      | [tag; range; "<>"; symbol] when symbol = name -> Some (tag, range)
      | _ -> None) lines with
    | [(tag, range)] when tag = kind -> range
    | _ -> failwith ("Expected one " ^ kind ^ " declaration for " ^ name) in
  let written kind name =
    let range = declaration kind name in
    if bytes name range <> name then
      failwith ("Wrong written identifier range for " ^ name);
    range in
  List.iter (fun (kind, name) -> ignore (written kind name))
    ["class", "HasMarker"; "proj", "marker"; "proj", "flag";
     "rec", "NativeInput"; "proj", "run_input"];
  let at_owner owner projections =
    let anchor = written "rec" owner in
    List.iter (fun name ->
      if declaration "proj" name <> anchor then
        failwith ("Projection not anchored at " ^ owner ^ ": " ^ name))
      projections in
  at_owner "MarkedInput" ["selected_marker"; "MarkedInputToNativeInput"];
  at_owner "FlaggedInput"
    ["FlaggedInputToNativeInput"; "FlaggedInput_inputMarker";
     "FlaggedInput_inputFlag"];
  let has_reference name =
    List.exists (function
      | [pos; "MinksTests.DeclarationAnchors"; "<>"; symbol; _]
          when symbol = name && String.starts_with ~prefix:"R" pos ->
          bytes name (String.sub pos 1 (String.length pos - 1)) = name
      | _ -> false) lines in
  List.iter (fun name ->
    if not (has_reference name) then
      failwith ("Missing reference to generated projection: " ^ name))
    ["selected_marker"; "MarkedInputToNativeInput"; "FlaggedInput_inputMarker"];
  print_endline "Minks projection declarations, source ranges and references passed."
