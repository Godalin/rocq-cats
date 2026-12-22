From elpi Require Import elpi.
From Minks Require Import Spec Component.

(** * Inspect mixins, structures and component keys

    Inspection explains the component choices used by the generator: the
    parameters of a mixin, the fields and views of a structure, and the
    declaration that each component key denotes. Component origins come
    from the declaration. Field registrations are read in the caller's
    scope, so a local [Remove Hints] affects the corresponding label. *)

Elpi Command minks.inspect.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate Plugin "minks.projection-search".
Elpi Accumulate File minks.spec.
Elpi Accumulate File minks.component.
Elpi Accumulate lp:{{
  % Read names from the current telescope so discharged parameters appear
  % in order and local definitions consume no positions.
  pred parameter-names i:term, o:list id.
  parameter-names (prod N _ B) [S | Ss] :- !, coq.name->id N S, pi x\ parameter-names (B x) Ss.
  parameter-names (let _ _ V B) Ss :- !, parameter-names (B V) Ss.
  parameter-names _ [].

  pred section-lines i:string, i:list string, o:list string.
  section-lines _ [] [].
  section-lines Title [Line | Lines] [Title, Line | Lines].

  % A qualified lookup can read a view before its module is imported.
  % Read the caller's tables for the active mode, including any manual
  % registrations made after the declaration.
  pred registration-label i:bool, i:bool, o:string.
  registration-label ff ff "explicit".
  registration-label tt ff "Coercion".
  registration-label ff tt "Canonical".
  registration-label tt tt "Coercion, Canonical".

  % ---------------------------------------------------------------------
  % Field types are printed in the input syntax of Struct entries: a
  % component by its key, an ordinary parameter as param:Name, a
  % projection applied to inputs in parentheses, otherwise the Rocq term.
  % A projection of a packed base reads as the key of its field.
  typeabbrev labels (list (pair term id)).

  pred input-text i:labels, i:term, o:string.
  input-text Env T L :- std.mem Env (pr T K), !, L = K.
  input-text _ T L :- ordinary-binding N T, !, L is "param:" ^ N.
  input-text Env T L :- projection-app T C Args, !,
    std.map Args (input-text Env) Ls,
    L is "(" ^ {coq.gref->id (const C)} ^ " " ^ {std.string.concat " " Ls} ^ ")".
  input-text _ T L :- (@ppall! => coq.term->string T S), L is "(" ^ S ^ ")".

  pred projection-app i:term, o:constant, o:list term.
  projection-app T C Args :-
    coq.safe-dest-app T Head Args, Args = [_ | _], head-ref Head (const C),
    coq.env.projection? C _.

  % The fields of a packed base, read through its projections.
  pred base-labels i:inductive, i:term, o:labels.
  base-labels Base X Env :-
    field-classes Base Rows,
    std.map-filter Rows (r\l\ sigma c key t p n\ r = pr (const c) (field-names key _),
      coq.env.primitive-projection? p c n, t = app [primitive (proj p n), X],
      l = pr t key) Env.

  % Label mixin fields with their supplying parents. Render a whole base
  % as a Rocq type, including its applied parameters.
  pred type-text i:labels, i:list inductive, i:string, i:id, i:term, o:string.
  type-text Env Parents Mode Key Ty Line :-
    component-text Env Ty Text, !,
    parent-sources Parents Key Sources,
    if (Sources = []) (Suffix = " (declared here)")
      (Suffix is " (from " ^ {std.string.concat ", " Sources} ^ ")"),
    Line is "  " ^ Key ^ " : " ^ Text ^ Suffix ^ Mode.
  type-text Env _ Mode Key Ty Line :-
    if (Ty = sort _) (Label = "Type") (
      coq.safe-dest-app Ty Head Args, head-ref Head Ref,
      std.map Args (input-text Env) Labels,
      std.string.concat " " [{coq.gref->id Ref} | Labels] Label),
    Line is "  " ^ Key ^ " : " ^ Label ^ Mode.

  % A component type: its mixin and its inputs.
  pred component-text i:labels, i:term, o:string.
  component-text Env Ty Text :-
    mixin-head Ty (some Ref), coq.safe-dest-app Ty _ Args,
    std.map Args (input-text Env) Labels,
    Text is {coq.gref->id Ref} ^ " " ^ {bracketed Labels}.

  % Resolve the current spelling in the child first. Match each parent
  % by identity so a renamed field still reports all its sources.
  pred parent-sources i:list inductive, i:id, o:list id.
  pred parent-classes o:list (pair id (list identity)).
  parent-sources Parents Key Sources :-
    if (parent-classes Classes, std.mem Classes (pr Key Class))
      (std.map-filter Parents (p\n\ sigma rows\ field-classes p rows,
         std.exists rows (r\ sigma class\ field-class r class, meets class Class),
         coq.gref->id (indt p) n) Sources)
      (Sources = []).

  % ---------------------------------------------------------------------
  % Mixins: each class parameter in telescope order, by its binder name.
  % An ordinary parameter shows its Rocq type; a component witness shows
  % its mixin and inputs as in Struct entries.
  pred mixin-lines i:term, i:labels, i:list bool, o:list string.
  mixin-lines (let _ _ V B) Env Cs Ls :- !, mixin-lines (B V) Env Cs Ls.
  mixin-lines (prod N Ty B) Env [Component | Cs] [Line | Ls] :- !,
    coq.name->id N Name,
    if (Component = tt) (Label = Name) (Label is "param:" ^ Name),
    if (Component = tt, component-text Env Ty T) (Text = T) (coq.term->string Ty Text),
    Line is "  " ^ Name ^ " : " ^ Text,
    @pi-decl N Ty x\ mixin-lines (B x) [pr x Label | Env] Cs Ls.
  mixin-lines _ _ [] [].

  pred mixin-report i:id, i:gref, i:list gref, i:list bool, o:list string.
  mixin-report Name Ref Direct Components Lines :-
    std.map Direct coq.gref->id Parents,
    Title is "Minks mixin " ^ Name,
    Dependencies is "Direct dependencies: " ^ {bracketed Parents},
    coq.env.typeof Ref Raw,
    beta Raw Ty,
    mixin-lines Ty [] Components Params,
    combination-lines Ref Extra,
    Lines = [Title, Dependencies, "Parameter order:" | {std.append Params Extra}].

  % The export metadata pairs keys with projections of the source
  % structure for sharing. Only the keys are needed here. The export
  % has its own projections, in the order of its remaining fields.
  pred combination-lines i:gref, o:list string.
  combination-lines (indt I) Lines :-
    mixin-combination (indt I) Base Fixed Remaining Ctor, !,
    coq.env.indt I tt N _ _ _ _, coq.env.typeof (indc Ctor) CtorTy,
    std.map Remaining (r\k\ r = pr k _) Keys,
    minks.stored-projections I Projections,
    std.length Fixed F, Ordinary is N - F,
    open-export CtorTy Base Ordinary Fixed [] (env\fixed\fields\
      (std.map fixed (f\l\ sigma k t\ f = pr k t, type-text env [] " [fixed]" k t l) FixedLines,
       std.map2 fields Projections (projection-line env []) Fields)) Keys,
    if (Base = some B) (
      coq.gref->id (indt B) BaseName, BaseLine is "Packed base: " ^ BaseName,
      section-lines "Additional fixed components:" FixedLines Additional,
      std.append [BaseLine | Additional] ["Remaining components:" | Fields] Lines)
     (FixedLine is "Fixed keys: " ^ {bracketed Fixed},
      Lines = [FixedLine, "Expanded components:" | Fields]).
  combination-lines _ [].

  % The packed base, when present, is the last ordinary parameter.
  % Fixed keys then bind parameters and the remaining keys bind fields.
  pred open-export i:term, i:option inductive, i:int, i:list id, i:labels,
      i:(labels -> list (pair id term) -> list (pair id term) -> prop), i:list id.
  open-export (let N Ty V B) Base O Fs Env K Keys :- !,
    @pi-def N Ty V x\ open-export (B x) Base O Fs Env K Keys.
  open-export (prod N Ty B) (some I) 1 Fs Env K Keys :- !,
    @pi-decl N Ty x\ sigma labels all\ base-labels I x labels, std.append labels Env all,
      open-fixed (B x) Fs all [] K Keys.
  open-export (prod N Ty B) Base O Fs Env K Keys :- O > 0, !,
    coq.name->id N Name, P is O - 1,
    @pi-decl N Ty x\ open-export (B x) Base P Fs [pr x {calc ("param:" ^ Name)} | Env] K Keys.
  open-export T none 0 Fs Env K Keys :- open-fixed T Fs Env [] K Keys.

  pred open-fixed i:term, i:list id, i:labels, i:list (pair id term),
      i:(labels -> list (pair id term) -> list (pair id term) -> prop), i:list id.
  open-fixed (let N Ty V B) Fs Env Acc K Keys :- !,
    @pi-def N Ty V x\ open-fixed (B x) Fs Env Acc K Keys.
  open-fixed (prod N Ty B) [F | Fs] Env Acc K Keys :- !,
    @pi-decl N Ty x\ open-fixed (B x) Fs [pr x F | Env] [pr F Ty | Acc] K Keys.
  open-fixed T [] Env Acc K Keys :-
    std.rev Acc Fixed, open-fields-by-key T Keys Env [] (env\fields\ K env Fixed fields).

  % Extend the label environment as each residual field comes into scope.
  % Later dependent types can then refer to earlier keys.
  pred open-fields-by-key i:term, i:list id, i:labels, i:list (pair id term),
      i:(labels -> list (pair id term) -> prop).
  open-fields-by-key (prod N Ty B) [K | Ks] Env Acc Done :- !,
    @pi-decl N Ty x\ open-fields-by-key (B x) Ks [pr x K | Env] [pr K Ty | Acc] Done.
  open-fields-by-key _ [] Env Acc Done :- Done Env {std.rev Acc}.

  % Query the inspected record's own projection. Packed fields and
  % export fields can share a key while their hints differ in scope.
  pred projection-line i:labels, i:list inductive, i:pair id term, i:gref, o:string.
  projection-line Env Parents (pr Key Ty) P Line :-
    field-mode Ty P Mode, type-text Env Parents Mode Key Ty Line.

  % Check a mixin projection's named hint or a native field's coercion in
  % the caller's environment.
  pred field-mode i:term, i:gref, o:string.
  field-mode Ty P Mode :- mixin-head Ty (some Ref), !,
    if (minks.projection-enabled P Ref)
      (Mode = " [instance]") (Mode = " [explicit]").
  field-mode _ P Mode :-
    if (coq.coercion.db Db, std.mem Db (coercion P _ _ _))
      (Mode = " [Coercion]") (Mode = " [explicit]").

  % ---------------------------------------------------------------------
  % Structures.

  pred field-lines i:labels, i:list inductive, i:comp, i:gref, o:list string.
  field-lines Env Parents (comp _ Key History _ _ Ty) P [Line | Retired] :-
    projection-line Env Parents (pr Key Ty) P Line,
    if (History = [_ | _])
      (Row is "    Retired keys: " ^ {bracketed History}, Retired = [Row])
      (Retired = []).

  % Read active rules once per stored projection. Display packers in
  % declaration order, including explicit maps without a registered rule.
  pred packing-lines i:list gref, i:list constant, o:list string.
  packing-lines Fields Packers Lines :-
    std.map Fields minks.packing-rules Rows, std.flatten Rows Rules,
    if (std.mem Rules (pr none Ctor))
      (Flat = [{calc ("  " ^ {coq.gref->id Ctor} ^ " [base, overlap]")}])
      (Flat = []),
    std.map Packers (p\l\ sigma mode\
      if (std.mem Rules (pr (some _) (const p))) (mode = " [exact]") (mode = ""),
      l is "  " ^ {coq.gref->id (const p)} ^ mode) Extensions,
    std.append Flat Extensions Lines.

  % Combine stored outgoing maps with live Rocq tables. An explicit label
  % means the function exists without an active automatic registration.
  pred struct-report i:inductive, i:list struct-parent, i:id, i:list id, i:list inductive, i:labels,
      i:list comp, i:list struct-conversion, i:list constant, i:list (pair inductive (list id)),
      o:list string.
  struct-report I Declared Name Params Parents Env Cs Views Packers Exports Lines :-
    std.map Declared parent-label Names,
    Title is "Minks structure " ^ Name,
    if (Params = []) (Header = [Title])
      (ParamLine is "Parameters: " ^ {bracketed Params}, Header = [Title, ParamLine]),
    if (Names = []) (ParentLine = "Direct parents: none")
      (ParentLine is "Direct parents: " ^ {std.string.concat ", " Names}),
    std.map Cs (c\k\ sigma key class\ c = comp class key _ _ _ _, k = pr key class) Classes,
    minks.stored-projections I Projections,
    (parent-classes Classes => std.map2 Cs Projections (field-lines Env Parents) FieldRows),
    coq.coercion.db Coercions, coq.CS.db Canonicals,
    std.map Views (v\l\ sigma ref coercible canonical label\
      v = conversion _ _ ref,
      if (std.mem Coercions (coercion (const ref) _ _ _)) (coercible = tt) (coercible = ff),
      if (std.mem Canonicals (cs-instance _ _ (const ref))) (canonical = tt) (canonical = ff),
      registration-label coercible canonical label,
      l is "  " ^ {coq.gref->id (const ref)} ^ " [" ^ label ^ "]") ViewLines,
    packing-lines Projections Packers PackerLines,
    std.map Exports (e\l\ sigma export keys\ e = pr export keys,
      l is "  " ^ {coq.gref->id (indt export)} ^ " " ^ {bracketed keys}) ExportLines,
    section-lines "Conversions:" ViewLines Conversions,
    section-lines "Packing functions:" PackerLines Packing,
    section-lines "Relative interfaces:" ExportLines Interfaces,
    std.flatten [Header, [ParentLine, "Packed fields:"], {std.flatten FieldRows},
                 Conversions, Packing, Interfaces] Lines.

  % Choose a report by the registered declaration kind. Read the current
  % telescope so a Section or module application is reflected in the
  % output.
  pred inspect-lines i:id, i:gref, o:list string.
  inspect-lines Name (indt I) Lines :-
    mixin-bindings I Direct Bindings, !,
    std.map Bindings (b\c\ if (b = none) (c = ff) (c = tt)) Components,
    mixin-report Name (indt I) Direct Components Lines.
  inspect-lines Name (indt I) Lines :-
    mixin-combination (indt I) _ Fixed _ _, !,
    coq.env.indt I tt N _ _ _ _, Ordinary is N - {std.length Fixed},
    std.map {std.iota N} (i\c\ if (i < Ordinary) (c = ff) (c = tt)) Components,
    mixin-report Name (indt I) [] Components Lines.
  inspect-lines Name (indt I) Lines :-
    metadata I (packed Declared _ Packers Exports), !,
    struct-views I Views, struct-ancestors Declared Parents,
    coq.env.typeof (indt I) Arity, parameter-names Arity Params,
    generic-context I (ps\cs\ sigma env params comps\
      std.map2 ps Params (x\n\p\ p = pr x {calc ("param:" ^ n)}) params,
      std.map cs (c\p\ sigma x k\ comp-var c x, comp-key c k, p = pr x k) comps,
      std.append comps params env,
      struct-report I Declared Name Params Parents env cs Views Packers Exports Lines).

  % Distinguish same-spelled views from different modules whenever
  % the key report also qualifies the corresponding origins.
  pred view-line i:bool, i:key-view, o:string.
  view-line Qualify (key-view R F I P) Line :-
    if (Qualify = tt)
      (coq.gref->path R Path, std.string.concat "." {std.append Path [{coq.gref->id R}]} Name)
      (coq.gref->id R Name),
    if (R = indt I, F = P) (Suffix = "")
      (Suffix is " via " ^ {coq.gref->id (indt I)} ^ "." ^ {coq.gref->id P}),
    Line is "Key view: " ^ Name ^ ", " ^ {coq.gref->id F} ^ Suffix.

  pred inspect i:id, i:gref.
  inspect Name Ref :-
    if (key-view-of Ref (key-view Ref F I P))
      (view-line ff (key-view Ref F I P) Line,
       inspect-lines {coq.gref->id (indt I)} (indt I) Body, Lines = [Line | Body])
      (inspect-lines Name Ref Lines),
    coq.say {std.string.concat "\n" Lines}.

  % A spelling, an alias and a projection may all find the same key.
  % Keep each kind of path, but emit only one descriptor per origin.
  kind inspect-path type.
  type key-match inspect-path.
  type alias-match, projection-match gref -> inspect-path.
  pred inspect-groups i:list (pair gref inspect-path),
      o:list (pair gref (pair (list gref) (list gref))).
  inspect-groups [] [].
  inspect-groups [pr Origin Path | Rest] [pr Origin (pr Aliases Refs) | Groups] :-
    std.partition Rest (hit\ hit = pr Origin _) Same Other,
    Hits = [pr Origin Path | Same],
    std.map-filter Hits (hit\p\ hit = pr _ (alias-match p)) Aliases,
    std.map-filter Hits (hit\p\ hit = pr _ (projection-match p)) Refs,
    inspect-groups Other Groups.

  % Group key, alias and projection matches by origin. Qualify the titles
  % when the input was qualified or identifies multiple origins.
  pred key-reports i:id, i:list located, o:bool,
      o:list (pair gref (pair (list gref) (list gref))).
  key-reports Name Found Qualify Groups :-
    std.findall (field-alias Name _) Matches,
    std.map Matches (m\hit\ sigma p origin\ m = field-alias _ p,
      projection-origin (const p) origin, hit = pr origin (alias-match (const p))) Aliases,
    std.map-filter Found (l\hit\ sigma p origin\ l = loc-gref (const p),
      coq.env.projection? p _, projection-origin (const p) origin,
      hit = pr origin (projection-match (const p))) Refs,
    lookup-key Name _ Prefix Keys,
    std.map Keys (p\hit\ hit = pr {projection-origin p} key-match) Resolved,
    inspect-groups {std.flatten [Resolved, Aliases, Refs]} Groups,
    if (Prefix = [], Groups = [_]) (Qualify = ff) (Qualify = tt).

  main [str Name] :- !,
    coq.locate-all Name Found,
    if (std.mem Found (loc-gref Ref), inspect Name Ref) (Declaration = tt) (Declaration = ff),
    key-reports Name Found Qualify Groups,
    if (Groups = []) (std.assert! (Declaration = tt) ("No registered Minks declaration or key named " ^ Name))
      (std.map Groups (g\r\ sigma origin paths first\ g = pr origin paths,
         first-entry origin first, r = pr first paths) Reports,
       minks.print-key-reports Name Qualify Reports,
       std.forall Groups (g\ sigma origin info\ g = pr origin _,
         key-view-of origin info, coq.say {view-line Qualify info})).
  main _ :- coq.error "Usage: Minks.Inspect Name.".
}}.
Elpi Accumulate Db minks.flat.db.
