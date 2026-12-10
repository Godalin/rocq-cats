From elpi Require Import elpi.
From Minks Require Import
  Mixin
  Spec
  Flat
  Relative.

(** * Declare and inspect structures

    Declarations combine previously generated parents with new mixins.
    Inspection explains the component choices used by the generator. *)

Elpi Command minks.struct.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate File minks.flat.
Elpi Accumulate File minks.relative.
Elpi Accumulate lp:{{
  pred usage.
  usage :-
    coq.error "Usage: Minks.Struct Name [extends Parent arg ..., ...]"
      "[with key : Mixin | old as new | [keys] : Export, ...]"
      "[exports Interface [key, ...], ...].".

  kind pending-slot type.
  type rename id -> id -> pending-slot.
  type pending slot-binder -> term -> option (list id) -> pending-slot.

  pred field-terms i:list (pair slot-binder (option (list id))), i:list argument, o:list pending-slot.
  field-terms [] [] [].
  field-terms [pr (renamed-keys K N) none | Fs] Args [rename K N | Slots] :- !,
    field-terms Fs Args Slots.
  field-terms [pr Binder Deps | Fs] [trm M | Args] [pending Binder M Deps | Slots] :-
    field-terms Fs Args Slots.

  pred argument-label i:term, o:string.
  argument-label T Label :-
    coq.term->string T Text,
    if (coq.env.global _ T ; T = sort _) (Label = Text)
      (Label is "(" ^ Text ^ ")").

  % The command passes the whole application so Rocq elaborates dependent
  % arguments, implicit conversions and holes at their expected types.
  pred resolve-parent i:argument, o:struct-parent.
  resolve-parent (trm (sort (typ _))) (native-parent sort-head []) :- !.
  resolve-parent (trm T) Parent :-
    coq.safe-dest-app T Head Args, coq.env.global Ref Head,
    std.map Args argument-label Labels,
    if (Ref = indt I, struct-spec I _ _) (Parent = named-parent I Labels)
      (Parent = native-parent (ref-head Ref) Labels).

  % The wrapper's single field must have exactly the written native type.
  pred parent-type i:struct-parent, i:argument, o:(pair inductive term).
  parent-type (named-parent I _) (trm T) (pr I T) :-
    coq.safe-dest-app T Head _, (Head = pglobal (indt I) _ ; Head = global (indt I)), !.
  parent-type (named-parent I _) (trm T) (pr I Ty) :-
    coq.safe-dest-app T _ Args, coq.env.indt I tt _ _ _ [K] _,
    coq.env.global (indc K) Make, coq.mk-app Make Args Applied,
    coq.typecheck Applied (prod _ Native Result) ok, coq.unify-eq Native T ok,
    pi x\ Ty = Result x.

  pred ancestor-type i:inductive, i:term, i:list term, i:inductive, o:(pair inductive term).
  ancestor-type I Ty Args Parent (pr Parent Result) :-
    struct-view I Parent C _, coq.env.global (const C) View,
    coq.mk-app View Args Applied, coq.typecheck Applied (prod _ Source Body) ok,
    coq.unify-eq Ty Source ok, pi x\ Result = Body x.

  % Read the instances of the parents and of their ancestors. Two paths to
  % the same declared ancestor must agree on its inputs.
  pred scope-parents i:list (pair inductive term), i:prop.
  scope-parents [] Goal :- Goal.
  scope-parents [pr I Ty | Rest] Goal :-
    if (parent-instance I Prior)
      (std.assert-ok! (coq.unify-eq Ty Prior) "Incompatible applications of a shared parent",
       scope-parents Rest Goal)
      (struct-spec I Ps _, struct-ancestors Ps Parents, coq.safe-dest-app Ty _ Args,
       std.map Parents (ancestor-type I Ty Args) More,
       parent-instance I Ty => scope-parents {std.append More Rest} Goal).

  % ---------------------------------------------------------------------
  % Merge: the fields of the direct parents, in order.

  % Components with meeting identity classes are one component. Unrenamed
  % native fields with the same key may also share, as for aliased heads.
  pred can-share i:comp, i:list identity, i:id, i:list id, i:option gref.
  can-share (comp K _ _ _ _ _) Class _ _ _ :- meets K Class, !.
  can-share (comp _ Key [] none _ _) _ Key [] none.

  % An explicitly renamed spelling wins over its original; among renamed
  % spellings the first parent wins. Every other spelling is retired.
  pred share-names i:id, i:list id, i:id, i:list id, o:id, o:list id.
  share-names CK CH K H NK NH :-
    if (CH = [_ | _]) (NK = CK) (if (H = [_ | _]) (NK = K) (NK = CK)),
    add-distinct {std.append [CK | CH] [K | H]} [] Spellings,
    std.filter Spellings (s\ not (s = NK)) NH.

  pred merge-rows i:term, i:list (pair gref field-names), i:list comp, i:list term,
      i:(list comp -> list term -> prop).
  merge-rows _ [] Cs Xs K :- K Cs {std.rev Xs}.
  merge-rows (prod _ Ty Body) [R | Rows] Cs Xs K :-
    R = pr _ (field-names Key History _), field-class R Class, mixin-head Ty Head,
    if (std.mem Cs C, can-share C Class Key History Head)
      (merge-comp C Class Key History Ty Cs Shared X,
       merge-rows (Body X) Rows Shared [X | Xs] K)
      (coq.id->name Key Name,
       @pi-decl Name Ty x\
         merge-rows (Body x) Rows {std.append Cs [comp Class Key History Head x Ty]} [x | Xs] K).

  pred merge-comp i:comp, i:list identity, i:id, i:list id, i:term, i:list comp, o:list comp, o:term.
  merge-comp C Class Key History Ty Cs Shared X :-
    C = comp CClass CKey CHistory Head X CTy,
    std.assert! (compatible Cs Head Ty CTy) ("Incompatible definitions of component " ^ CKey),
    share-names CKey CHistory Key History NKey NHistory,
    std.filter Class (o\ not (std.mem CClass o)) New, std.append CClass New Merged,
    std.map Cs (c\d\ if (c = C) (d = comp Merged NKey NHistory Head X CTy) (d = c)) Shared.

  % Components common to two or more direct parents come first.
  pred merge-parents i:list inductive, i:list comp, i:list (list term),
      i:(list comp -> list (list term) -> prop).
  merge-parents [] Cs Rev K :-
    std.rev Rev Branches,
    std.partition Cs (c\ sigma x\ comp-var c x, shared-var x Branches) Shared Rest,
    std.append Shared Rest Ordered, distinct-spellings Ordered, K Ordered Branches.
  merge-parents [P | Ps] Cs Rev K :-
    parent-instance P Ty, constructor-fields P Ty Fields, field-classes P Rows,
    merge-rows Fields Rows Cs [] (cs\xs\ merge-parents Ps cs [xs | Rev] K).

  pred shared-var i:term, i:list (list term).
  shared-var X [B | Bs] :-
    if (std.mem B X) (std.exists Bs (b\ std.mem b X)) (shared-var X Bs).

  pred distinct-spellings i:list comp.
  distinct-spellings [].
  distinct-spellings [C | Cs] :-
    std.forall {comp-spellings C} (require-fresh Cs), distinct-spellings Cs.

  % ---------------------------------------------------------------------
  % Resolve: the arguments of a mixin or of the fixed inputs of an export.

  % An ordinary parameter takes any component; a mixin witness and a fixed
  % export component need the same mixin head and dependency identities.
  % Fixed components are distinct and prefer the export's own key.
  kind param-role type.
  type ordinary, witness, fixed param-role.

  pred fits i:term, i:list comp, i:comp.
  fits Dom Cs (comp _ _ _ Head _ Ty) :-
    mixin-head Dom Head,
    if (Head = some _) (comp-deps Cs Dom D, comp-deps Cs Ty D) true.

  pred choose i:param-role, i:option id, i:term, i:list comp, i:list term, o:term.
  choose ordinary _ _ Cs _ X :- std.mem Cs C, comp-var C X.
  choose witness _ Dom Cs _ X :- std.mem Cs C, fits Dom Cs C, comp-var C X.
  choose fixed Preferred Dom Cs Used X :-
    if (Preferred = some K, keyed Cs K C, fits Dom Cs C, comp-var C X, not (std.mem Used X))
      true (std.mem Cs C, fits Dom Cs C, comp-var C X, not (std.mem Used X)).

  pred candidate i:term, i:list param-role, i:list (option id), i:list comp, i:list term,
      o:list term.
  candidate (let _ _ V B) Rs Ps Cs Used Out :- !, candidate (B V) Rs Ps Cs Used Out.
  candidate (prod _ Dom B) [R | Rs] [P | Ps] Cs Used [X | Out] :- !,
    choose R P Dom Cs Used X,
    if (R = fixed) (Next = [X | Used]) (Next = Used),
    candidate (B X) Rs Ps Cs Next Out.
  candidate _ [] [] _ _ [].

  % A written in-scope parameter is checked by Rocq alone.
  pred check-written i:term, i:list param-role, i:list term, i:list comp, i:list term.
  check-written (let _ _ V B) Rs Ts Cs Used :- !, check-written (B V) Rs Ts Cs Used.
  check-written (prod _ Dom B) [R | Rs] [T | Ts] Cs Used :- !,
    if (with-var Cs T C) (R = ordinary ; fits Dom Cs C) true,
    if (R = fixed) (not (std.mem Used T), Next = [T | Used]) (Next = Used),
    check-written (B T) Rs Ts Cs Next.
  check-written _ [] [] _ _.

  % Dependencies are read after eliminating applied lambdas, as at registration.
  pred parameter-telescope i:term, o:term.
  parameter-telescope Head Ty :-
    coq.typecheck Head Raw ok,
    (@redflags! coq.redflags.beta => coq.reduction.lazy.norm Raw Ty).

  pred typecheck-arguments i:term, i:list term.
  typecheck-arguments Head Args :- coq.mk-app Head Args Ty, coq.typecheck-ty Ty _ ok.

  pred resolve i:(pair string (pair string string)), i:term, i:list param-role,
      i:list (option id), i:option (list id), i:list comp, o:list term.
  resolve (pr _ (pr _ Mismatch)) Head Roles _ (some Keys) Cs Args :- !,
    std.map Keys (spelling-term Cs) Args,
    parameter-telescope Head Ty,
    if (check-written Ty Roles Args Cs [], typecheck-arguments Head Args) true
      (coq.error {selection-message Mismatch Head Cs (some Keys) []}).
  resolve (pr Missing (pr Ambiguous _)) Head Roles Preferred none Cs Args :-
    parameter-telescope Head Ty,
    std.findall (candidate Ty Roles Preferred Cs [] _) Rows,
    std.map Rows (r\a\ r = candidate _ _ _ _ _ a) Candidates,
    % Check each candidate without retaining its universe constraints.
    std.filter Candidates (a\ not (not (typecheck-arguments Head a))) Matches,
    std.map Matches (a\c\ c = pr [] a) Legal,
    select-candidate unique-legal Legal Result,
    if (Result = chosen Args) true (
      if (Result = no-choice) (Message = Missing) (Message = Ambiguous),
      coq.error {selection-message Message Head Cs none Matches}).

  % A written spelling names a current component or an in-scope parameter.
  pred spelling-term i:list comp, i:id, o:term.
  spelling-term Cs K T :-
    if (keyed Cs K C)
      (if (ordinary-binding K _) (coq.error "Both a parameter and a field have the name:" K)
         (comp-var C T))
      (require-fresh Cs K,
       if (ordinary-binding K V) (T = V)
         (std.map Cs comp-key Keys,
          FieldList is "Available fields: " ^ {bracketed Keys},
          ParamList is "In-scope parameters: " ^ {bracketed {scope-parameters} },
          Title is "Unknown component input: " ^ K,
          coq.error {std.string.concat "\n" [Title, FieldList, ParamList]})).

  % Describe the Rocq telescope at the same occurrence used for selection.
  pred argument-labels i:term, o:list string.
  argument-labels (prod Name Ty Rest) [Label | Labels] :-
    coq.name->id Name N, Label is N ^ " : " ^ {coq.term->string Ty},
    pi x\ @pi-decl Name Ty x\ argument-labels (Rest x) Labels.
  argument-labels (let _ _ Value Rest) Labels :- argument-labels (Rest Value) Labels.
  argument-labels (sort _) [].

  pred argument-text i:list comp, i:term, o:string.
  argument-text Cs X Label :- with-var Cs X C, !, comp-key C Label.
  argument-text _ X Label :- ordinary-binding Label X, !.
  argument-text _ T Label :- coq.term->string T Label.

  pred selection-message i:string, i:term, i:list comp,
      i:option (list id), i:list (list term), o:string.
  selection-message Reason Head Cs Selection Matches Message :-
    coq.env.global Ref Head, coq.gref->id Ref M, coq.typecheck Head Ty ok,
    argument-labels Ty Expected,
    Show = (ts\s\ sigma labels\ std.map ts (argument-text Cs) labels, bracketed labels s),
    std.map Cs comp-key Fields,
    scope-parameters Params,
    Title is Reason ^ M,
    Order is "Expected arguments (in order): " ^ {bracketed Expected},
    Keys is "Available fields: " ^ {bracketed Fields},
    Context is "In-scope parameters: " ^ {bracketed Params},
    if (Selection = some Given)
      (Line is "Supplied arguments: " ^ {bracketed Given},
       std.length Expected Arity, std.length Given Count,
       if (Arity = Count) (Details = [Line])
         (Size is "Expected " ^ (int_to_string Arity)
            ^ " inputs, got " ^ (int_to_string Count) ^ ".",
          Details = [Line, Size]))
      (if (Matches = [First, Second | More])
        (if (More = []) (Suffix = "") (Suffix = " (additional matches omitted)"),
         Line is "Matching lists: " ^ {Show First} ^ " or " ^ {Show Second} ^ Suffix,
         Details = [Line, "Specify the intended list in brackets."])
        (if (Params = [])
          (Details = ["Omitted arguments require compatible fields in scope."])
          (Details = ["Omitted arguments are inferred from fields. Supply in-scope parameters explicitly in brackets."]))),
    std.string.concat "\n" [Title, Order, Keys, Context | Details] Message.

  % ---------------------------------------------------------------------
  % With entries, in order.

  % A new component remembers the key written at its introduction, the
  % visible key it reuses, and its projection name.
  kind local-row type.
  type local-row term -> id -> option gref -> option id -> local-row.

  pred entry-names i:slot-binder, i:term, o:list (pair id (option gref)), o:list (pair id id).
  entry-names Binder Head Bindings Projections :-
    coq.env.global Ref Head,
    if (mixin-combination Ref _ _ Parts _)
      (if (Binder = batch Written Aliases) true
         (coq.error "Use an ordered list of keys to bind an exported mixin:" Ref),
       if (Written = some Ks)
         (std.assert! (std.length Ks {std.length Parts}) "Wrong number of export keys",
          std.map Ks (k\b\ sigma n p\ binding-key k n p, b = pr n p) Bindings)
         (std.map Parts (p\b\ sigma k c\ p = pr k c, b = pr k (some (const c))) Bindings),
       if (Aliases = some Ns)
         (std.assert! (std.map2 Bindings Ns (b\n\p\ sigma k\ b = pr k _, p = pr k n) Projections)
            "Wrong number of projection names")
         (Projections = []))
      (if (Binder = single K Alias) true (coq.error "A primitive mixin needs one key:" Ref),
       binding-key K Short Origin, Bindings = [pr Short Origin],
       if (Alias = some P) (Projections = [pr Short P]) (Projections = [])).

  pred source-class i:option gref, o:list identity.
  source-class none [].
  source-class (some P) [origin O] :- projection-origin P O.

  % Introduce the fields of a telescope under the given keys.
  pred add-batch i:term, i:list (pair id (option gref)), i:list comp, i:(list comp -> prop).
  add-batch _ [] Cs K :- K Cs.
  add-batch (prod _ Ty B) [pr Key Source | Bs] Cs K :-
    std.assert-ok! (coq.typecheck-ty Ty _) ("Ill-typed component " ^ Key),
    source-class Source Class, mixin-head Ty Head, coq.id->name Key Name,
    @pi-decl Name Ty x\ add-batch (B x) Bs {std.append Cs [comp Class Key [] Head x Ty]} K.

  pred add-entry i:term, i:option (list id), i:list comp, i:list (pair id (option gref)),
      i:(list comp -> prop).
  add-entry Head Selection Cs Bindings K :-
    coq.env.global Ref Head, coq.gref->id Ref M,
    if (mixin-combination Ref _ Fixed _ Ctor)
      (Ref = indt E, coq.env.indt E tt N _ _ _ _, std.length Fixed F, P is N - F,
       std.map {std.iota P} (_\r\ r = ordinary) Prefix,
       std.map Fixed (_\r\ r = fixed) Rest, std.append Prefix Rest Roles,
       std.map {std.iota P} (_\o\ o = none) Unpreferred,
       std.map Fixed (k\o\ o = some k) Preferred, std.append Unpreferred Preferred Order,
       resolve (pr "Missing compatible arguments for exported mixin: "
                (pr "Ambiguous fixed parameters for exported mixin: "
                    "Component keys do not match the fixed export parameters: "))
         Head Roles Order Selection Cs Args,
       if (Head = pglobal _ U) (Make = pglobal (indc Ctor) U) (Make = global (indc Ctor)),
       coq.typecheck Make Ty ok, coq.subst-prod Args Ty Fields,
       add-batch Fields Bindings Cs K)
      (if (Ref = indt I, mixin-bindings I _ Stored) true (coq.error "Unregistered Minks mixin:" M),
       std.map Stored (b\r\ if (b = none) (r = ordinary) (r = witness)) Roles,
       std.map Stored (_\o\ o = none) Order,
       resolve (pr "Missing compatible arguments for mixin: "
                (pr "Ambiguous arguments for mixin: "
                    "Component keys do not match the mixin parameters: "))
         Head Roles Order Selection Cs Args,
       coq.mk-app Head Args Ty,
       add-batch (prod `_` Ty _\ sort prop) Bindings Cs K).

  pred add-entries i:list pending-slot, i:list comp, i:list local-row, i:list id,
      i:(list comp -> list local-row -> list id -> prop).
  add-entries [] Cs Ls Rs K :- K Cs Ls Rs.
  add-entries [rename Old New | Slots] Cs Ls Rs K :-
    require-fresh Cs New,
    if (keyed Cs Old C) true (coq.error "No current field named" Old),
    C = comp A _ H M X T,
    std.map Cs (c\d\ if (c = C) (d = comp A New [Old | H] M X T) (d = c)) Renamed,
    add-entries Slots Renamed Ls [New | Rs] K.
  add-entries [pending Binder Head Selection | Slots] Cs Ls Rs K :-
    entry-names Binder Head Bindings Projections,
    std.fold Bindings [] (b\seen\out\ sigma k\ b = pr k _,
      if (std.mem seen k) (coq.error "Component key is already in use or retired:" k)
        (require-fresh Cs k), out = [k | seen]) _,
    add-entry Head Selection Cs Bindings (cs\ added-entry Slots Cs cs Bindings Projections Ls Rs K).

  pred added-entry i:list pending-slot, i:list comp, i:list comp,
      i:list (pair id (option gref)), i:list (pair id id), i:list local-row, i:list id,
      i:(list comp -> list local-row -> list id -> prop).
  added-entry Slots Before After Bindings Projections Ls Rs K :-
    std.drop {std.length Before} After New,
    std.map2 New Bindings (c\b\l\ sigma x k s p\ comp-var c x, b = pr k s,
      if (std.mem Projections (pr k p)) (l = local-row x k s (some p)) (l = local-row x k s none)) Rows,
    add-entries Slots After {std.append Ls Rows} Rs K.

  % ---------------------------------------------------------------------
  % Declaration and registration.

  pred save-view i:struct-conversion.
  save-view (conversion Source Target Ref Mode) :-
    coq.elpi.accumulate execution-site "minks.flat.db"
      (clause _ _ (recorded-view Source Target Ref Mode)).

  pred scoped-args i:term, o:list argument.
  scoped-args (sort prop) [].
  scoped-args (let _ _ T Rest) [trm T | Args] :- scoped-args (Rest T) Args.

  pred open-header i:arity, i:list header-binder, i:id, i:int.
  open-header (parameter N Kind Ty Rest) Rev ID Count :- !,
    coq.id->name N Name,
    @pi-decl Name Ty x\ open-header (Rest x) [binder N Kind Ty x | Rev] ID Count.
  open-header (arity Body) Rev ID Count :-
    std.rev Rev H, scoped-args Body Full,
    struct-universes (upoly-decl Named _ _ _),
    (header-universes Named :- !) => (local-header H :- !) => main [str ID, int Count | Full].

  main [str "#discharged", str Name] :- !,
    coq.locate Name (indt I), coq.env.current-path Here,
    % Generated native bases have no standalone vernacular command to
    % replay at End. Refresh their generalized headers before the child.
    struct-spec I Parents _,
    std.forall Parents (p\ sigma base n\ p = named-parent base _,
      if (registered-header base _ _, coq.env.indt base tt n _ _ _ _,
          not (registered-header base n _)) (refresh-key-header base) true),
    refresh-key-header I,
    flat-structure Here I, find-views I [] Views, std.forall Views save-view.
  main [upoly-const-decl ID none Arity UD, int Count] :- !,
    struct-universes UD => open-header Arity [] ID Count.
  main [str Name, int Count | Args] :-
    if (std.split-at Count Args ParentArgs Rest,
        std.map ParentArgs resolve-parent Applications,
        minks.struct-syntax (pr Fields Exports), field-terms Fields Rest Slots) true usage,
    resolve-bases Applications (parents\
      std.assert! (std.map2 parents ParentArgs parent-type Named) "could not align parent types",
      scope-parents Named (build Name parents Slots Exports)).

  pred resolve-bases i:list struct-parent, i:(list struct-parent -> prop).
  resolve-bases [] K :- K [].
  resolve-bases [named-parent I Args | Ps] K :-
    resolve-bases Ps (rest\ K [named-parent I Args | rest]).
  resolve-bases [native-parent Head Args | Ps] K :-
    std.findall (native-base Head _) Known,
    Continue = (i\ resolve-bases Ps (rest\ K [named-parent i Args | rest])),
    if (Known = [native-base _ I]) (Continue I)
      (if (Known = []) (
         generate-base Head I,
         minks.stored-projections I [Field],
         Registration = native-base Head I,
         Signature = declared (indt I) (packed [] [field-names "carrier" [] []] [] []),
         coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ Registration),
         coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ Signature),
         Registration => Signature =>
           register-layout I [Field] [pr (pr "carrier" Field) []] (Continue I))
       (coq.error "Several visible bases for native parent; name the intended structure:" Head)).

  % A bare export fixes the components common to all direct parents.
  pred export-keys i:list (list term), i:list comp, i:option (list id), o:list id.
  export-keys _ _ (some Keys) Keys :- !.
  export-keys [] _ none [] :- !.
  export-keys Branches Cs none Keys :-
    std.map-filter Cs (c\k\ sigma x\ comp-var c x,
      std.forall Branches (b\ std.mem b x), comp-key c k) Keys.

  % Parameters of an inherited structure specialize existing fields. Only
  % locally written entries introduce or reuse a contextual key declaration.
  pred key-row i:list local-row, i:comp, i:gref, o:pair (pair id gref) (list id).
  key-row Locals (comp Class Key _ _ X _) P (pr (pr Original Source) Local) :-
    if (std.mem Locals (local-row X Original Reused _))
      (Local = [Original], if (Reused = some S) (Source = S) (Source = P))
      (Class = [origin Source | _], Original = Key, Local = []).

  % Make origins available both to subsequent commands and to view
  % generation in this command, before accumulated clauses become visible.
  pred with-origins i:list gref, i:list (pair (pair id gref) (list id)), i:prop.
  with-origins [] [] K :- K.
  with-origins [P | Ps] [pr (pr Key Source) Local | Rows] K :-
    if (P = Source)
      (if (Local = [Key])
         (Decl = some Key, coq.gref->path P Path,
          if (recorded-origin Q (some Key) Prior, coq.gref->path Q Path)
             (resolve-identity P Prior Id)
             (Id = pr P (pr tt Key)))
         (Decl = none, Id = pr P (pr ff Key)))
      (Decl = none,
       std.assert! (projection-identity Source Id) "Missing source component identity"),
    Row = registered-origin P Decl Id,
    coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ Row),
    recorded-origin P Decl Id => with-origins Ps Rows K.

  % Freeze binder modes at declaration, independently of later Arguments.
  % At End, snapshot only Rocq's newly generalized prefix.
  pred refresh-key-header i:inductive.
  refresh-key-header I :-
    coq.env.indt I tt N _ _ _ _,
    if (registered-header I N Existing) (Kinds = Existing) (
      std.findall (registered-header I _ _) Headers,
      std.fold Headers (pr 0 []) (row\best\out\ sigma n ks m prior\
        row = registered-header _ n ks, best = pr m prior,
        if (n > m) (out = pr n ks) (out = best)) (pr Old Suffix),
      minks.header-kinds I Current, Added is N - Old,
      std.take Added Current Prefix, std.append Prefix Suffix Kinds,
      coq.elpi.accumulate execution-site "minks.flat.db"
        (clause _ _ (registered-header I N Kinds))),
    recheck-layout I Kinds.

  pred check-reuses i:inductive, i:pair (list implicit_kind) (list key-identity),
      i:list gref, i:list key-identity, i:list (pair (pair id gref) (list id)), i:int.
  check-reuses _ _ [] [] [] _.
  check-reuses I Context [P | Ps] [pr Origin _ | Fields] [pr (pr Name _) Local | Rows] Index :-
    if (P = Origin ; Local = []) true
      (first-entry Origin Entry, minks.check-key Name Entry (pr I (pr Index Context)),
       coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ (reused-slot I Index Name))),
    Next is Index + 1, check-reuses I Context Ps Fields Rows Next.

  pred register-layout i:inductive, i:list gref, i:list (pair (pair id gref) (list id)), i:prop.
  register-layout I Ps Rows Continue :-
    with-origins Ps Rows (
      std.map Ps projection-identity Fields, distinct-origins Fields,
      minks.header-kinds I Kinds, std.length Kinds N, Header = registered-header I N Kinds,
      coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ Header),
      registered-header I N Kinds => (check-reuses I (pr Kinds Fields) Ps Fields Rows 0, Continue)).

  pred register-keys i:inductive, i:list comp, i:list local-row, i:prop.
  register-keys I Cs Locals Continue :-
    minks.stored-projections I Ps,
    std.map2 Cs Ps (key-row Locals) Rows,
    register-layout I Ps Rows Continue.

  % Index each written rename at its declaration, including intermediate
  % spellings when the same field is renamed twice in this structure.
  pred register-aliases i:inductive, i:list comp, i:list id.
  register-aliases I Cs Renames :-
    minks.stored-projections I Ps, std.map2 Cs Ps (c\p\r\ r = pr c p) Fields,
    std.forall Renames (a\ sigma c p\ std.mem Fields (pr c (const p)),
      std.mem {comp-spellings c} a, !,
      coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ (field-alias a p))).

  pred build i:id, i:list struct-parent, i:list pending-slot, i:list (pair id (option (list id))).
  build Name Applications Slots Exports :-
    struct-ancestors Applications FlatParents,
    std.assert! (ancestors FlatParents [] All) "Could not read the ancestors",
    merge-parents FlatParents [] [] (inherited\branches\
      add-entries Slots inherited [] [] (cs\locals\renames\
        complete Name Applications FlatParents All branches cs locals renames Exports)).

  pred complete i:id, i:list struct-parent, i:list inductive, i:list inductive,
      i:list (list term), i:list comp, i:list local-row, i:list id,
      i:list (pair id (option (list id))).
  complete Name Applications FlatParents All Branches Cs Locals Renames Exports :-
    std.forall Exports (e\ sigma ks\
      if (e = pr _ (some ks)) (std.forall ks (k\ if (keyed Cs k _) true (require-fresh Cs k))) true),
    add-distinct FlatParents [] ParentsRev, std.rev ParentsRev Parents,
    std.map-filter Locals (l\p\ sigma x f\ l = local-row x _ _ (some f), p = pr x f) Projections,
    declare-packed Name Parents Cs Projections I Args,
    register-keys I Cs Locals (
      register-aliases I Cs Renames,
      active-family I Args =>
        finish Name Applications Branches FlatParents {std.rev All} Cs Exports I).

  pred field-row i:comp, o:field-names.
  field-row (comp Class Key History _ _ _) (field-names Key History Extra) :-
    if (Class = [_ | Rest]) (class-origins Rest Extra) (Extra = []).

  pred finish i:id, i:list struct-parent, i:list (list term), i:list inductive,
      i:list inductive, i:list comp, i:list (pair id (option (list id))), i:inductive.
  finish Name Applications Branches Parents Ancestors Cs Exports I :-
    std.map Cs field-row Names,
    (declared (indt I) (packed Applications Names [] []) => (
      std.assert! (generate-views Name Parents Ancestors Cs I Views Packers)
        "Could not generate the structure",
      std.forall Views save-view,
      % Check exports in the context of the completed record and its actual inputs.
      family-global I (indt I) ChildTy,
      (parent-instance I ChildTy =>
        std.map Exports
          (e\out\ sigma label selection keys interface fixed\
            e = pr label selection, export-keys Branches Cs selection keys,
            std.assert! (@keep-alg-univs! =>
              generate-relative Name I Cs Ancestors Views label keys interface fixed)
              ("Could not generate relative interface " ^ label),
            out = pr interface fixed) Interfaces))),
    Data = packed Applications Names Packers Interfaces,
    coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ (declared (indt I) Data)).
  main _ :- usage.
}}.
Elpi Accumulate Db minks.flat.db.

Elpi Command minks.inspect.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate lp:{{
  pred parameter-names i:term, o:list id.
  parameter-names (prod N _ B) [S | Ss] :- !, coq.name->id N S, pi x\ parameter-names (B x) Ss.
  parameter-names (let _ _ V B) Ss :- !, parameter-names (B V) Ss.
  parameter-names _ [].

  pred section-lines i:string, i:list string, o:list string.
  section-lines _ [] [].
  section-lines Title [Line | Lines] [Title, Line | Lines].

  pred registration-label i:view-registration, o:string.
  registration-label explicit-view "explicit".
  registration-label coercion-view "Coercion".
  registration-label canonical-view "Canonical".
  registration-label coercion-canonical-view "Coercion, Canonical".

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
  projection-app (app [primitive (proj P _) | Args]) C Args :- !,
    coq.env.primitive-projection? P C _.
  projection-app T C Args :-
    coq.safe-dest-app T Head Args, Args = [_ | _], head-ref Head (const C),
    coq.env.projection? C _.

  % The fields of a packed base, read through its projections.
  pred base-labels i:inductive, i:term, o:labels.
  base-labels Base X Env :-
    field-classes Base Rows,
    std.map-filter Rows (r\l\ sigma c key t p n\ r = pr (const c) (field-names key _ _),
      coq.env.primitive-projection? p c n, t = app [primitive (proj p n), X],
      l = pr t key) Env.

  pred type-text i:labels, i:list inductive, i:string, i:id, i:term, o:string.
  type-text Env Parents Mode Key Ty Line :-
    mixin-head Ty (some Ref), !,
    coq.safe-dest-app Ty _ Args, std.map Args (input-text Env) Labels,
    parent-sources Parents Key Sources,
    if (Sources = []) (Suffix = " (declared here)")
      (Suffix is " (from " ^ {std.string.concat ", " Sources} ^ ")"),
    Line is "  " ^ Key ^ " : " ^ {coq.gref->id Ref} ^ " " ^ {bracketed Labels} ^ Suffix ^ Mode.
  type-text Env _ Mode Key Ty Line :-
    if (Ty = sort _) (Label = "Type") (
      coq.safe-dest-app Ty Head Args, head-ref Head Ref,
      std.map Args (input-text Env) Labels,
      std.string.concat " " [{coq.gref->id Ref} | Labels] Label),
    Line is "  " ^ Key ^ " : " ^ Label ^ Mode.

  % The direct parents with a field of the given current key.
  pred parent-sources i:list inductive, i:id, o:list id.
  pred parent-classes o:list (pair id (list identity)).
  parent-sources Parents Key Sources :-
    if (parent-classes Classes, std.mem Classes (pr Key Class))
      (std.map-filter Parents (p\n\ sigma rows\ field-classes p rows,
         std.exists rows (r\ sigma class\ field-class r class, meets class Class),
         coq.gref->id (indt p) n) Sources)
      (Sources = []).

  % ---------------------------------------------------------------------
  % Mixins: the parameter roles, with the inputs of each witness.
  kind mixin-param type.
  type mixin-val mixin-param.
  type mixin-dep gref -> list (dependency argument-ref) -> mixin-param.
  kind argument-ref type.
  type position int -> argument-ref.
  type section-ref constant -> argument-ref.
  kind dependency type -> type.
  type leaf A -> dependency A.
  type projection-input constant -> list (dependency A) -> dependency A.
  type host-input scoped-term -> list A -> dependency A.
  kind scoped-term type.
  type scope-arg (term -> scoped-term) -> scoped-term.
  type scope-body term -> scoped-term.

  pred parameter-input i:list (pair term argument-ref), i:term, o:dependency argument-ref.
  parameter-input Env T (leaf R) :- std.mem Env (pr T R), !.
  parameter-input Env T (projection-input C Args) :-
    projection-app T C Terms, !, std.map Terms (parameter-input Env) Args.
  parameter-input Env T (host-input Expr Refs) :- scope-term Env T Expr Refs.

  % Abstract exactly the inputs that occur in the term.
  pred scope-term i:list (pair term A), i:term, o:scoped-term, o:list A.
  scope-term [] T (scope-body Body) [] :- copy T Body.
  scope-term [pr Var Ref | Rest] T Expr Refs :-
    if (pi marker\ sigma body\ ((copy Var marker :- !) => copy T body), occurs marker body)
      (Expr = scope-arg Body, Refs = [Ref | More],
       pi x\ (copy Var x :- !) => scope-term Rest T (Body x) More)
      (scope-term Rest T Expr Refs).

  pred mixin-params i:term, i:list (pair term argument-ref), i:int, i:list (option selection),
      o:list mixin-param.
  mixin-params (let _ _ V B) Env N Bs Ps :- !, mixin-params (B V) Env N Bs Ps.
  mixin-params (prod _ Ty B) Env N [Binding | Bs] [P | Ps] :- !,
    if (Binding = none) (P = mixin-val) (
      mixin-head Ty (some Ref), coq.safe-dest-app Ty _ Args,
      std.map Args (parameter-input Env) Inputs, P = mixin-dep Ref Inputs),
    M is N + 1, pi x\ mixin-params (B x) [pr x (position N) | Env] M Bs Ps.
  mixin-params _ _ _ [] [].

  pred print-mixin i:id, i:gref, i:list gref, i:list (option selection).
  print-mixin Name Ref Direct Bindings :-
    std.map Direct coq.gref->id Parents,
    Title is "Minks mixin " ^ Name,
    Dependencies is "Direct dependencies: " ^ {bracketed Parents},
    coq.env.typeof Ref Raw,
    (@redflags! coq.redflags.beta => coq.reduction.lazy.norm Raw Ty),
    coq.env.section-variables Vars,
    std.map Vars (c\p\ p = pr (global (const c)) (section-ref c)) Ambient,
    mixin-params Ty Ambient 0 Bindings Params,
    Order is "Parameter order: " ^ {term_to_string Params},
    combination-lines Ref Extra,
    coq.say {std.string.concat "\n" [Title, Dependencies, Order | Extra]}.

  % An export prints its remaining fields over its parameters. Without a
  % packed base, the last parameters are the fixed components.
  pred combination-lines i:gref, o:list string.
  combination-lines (indt I) Lines :-
    mixin-combination (indt I) Base Fixed Remaining Ctor, !,
    coq.env.indt I tt N _ _ _ _, coq.env.typeof (indc Ctor) CtorTy,
    std.length Fixed F, Ordinary is N - F,
    if (Base = some B) (
      coq.gref->id (indt B) BaseName, BaseLine is "Packed base: " ^ BaseName,
      export-lines CtorTy (with-base B) Ordinary Fixed Remaining FixedLines Fields,
      section-lines "Additional fixed components:" FixedLines Additional,
      std.append [BaseLine | Additional] ["Remaining components:" | Fields] Lines)
     (FixedLine is "Fixed keys: " ^ {bracketed Fixed},
      export-lines CtorTy no-base Ordinary Fixed Remaining _ Fields,
      Lines = [FixedLine, "Expanded components:" | Fields]).
  combination-lines _ [].

  kind export-base type.
  type no-base export-base.
  type with-base inductive -> export-base.

  pred export-lines i:term, i:export-base, i:int, i:list id, i:list (pair id constant),
      o:list string, o:list string.
  export-lines CtorTy Base Ordinary Fixed Remaining FixedLines Fields :-
    std.map Remaining (r\k\ r = pr k _) Keys,
    open-export CtorTy Base Ordinary Fixed [] (env\fixed\fields\
      (std.map fixed (f\l\ sigma k t\ f = pr k t, type-text env [] " [fixed]" k t l) FixedLines,
       std.map2 fields Remaining (f\r\l\ sigma k t p m\ f = pr k t, r = pr _ p,
         field-mode t p m, type-text env [] m k t l) Fields))
      Keys.

  % Open the parameters, then the fields, collecting their labels.
  pred open-export i:term, i:export-base, i:int, i:list id, i:labels,
      i:(labels -> list (pair id term) -> list (pair id term) -> prop), i:list id.
  open-export (let N Ty V B) Base O Fs Env K Keys :- !,
    @pi-def N Ty V x\ open-export (B x) Base O Fs Env K Keys.
  open-export (prod N Ty B) (with-base I) 1 Fs Env K Keys :- !,
    @pi-decl N Ty x\ sigma labels all\ base-labels I x labels, std.append labels Env all,
      open-fixed (B x) Fs all [] K Keys.
  open-export (prod N Ty B) Base O Fs Env K Keys :- O > 0, !,
    coq.name->id N Name, P is O - 1,
    @pi-decl N Ty x\ open-export (B x) Base P Fs [pr x {calc ("param:" ^ Name)} | Env] K Keys.
  open-export T no-base 0 Fs Env K Keys :- open-fixed T Fs Env [] K Keys.

  pred open-fixed i:term, i:list id, i:labels, i:list (pair id term),
      i:(labels -> list (pair id term) -> list (pair id term) -> prop), i:list id.
  open-fixed (let N Ty V B) Fs Env Acc K Keys :- !,
    @pi-def N Ty V x\ open-fixed (B x) Fs Env Acc K Keys.
  open-fixed (prod N Ty B) [F | Fs] Env Acc K Keys :- !,
    @pi-decl N Ty x\ open-fixed (B x) Fs [pr x F | Env] [pr F Ty | Acc] K Keys.
  open-fixed T [] Env Acc K Keys :-
    std.rev Acc Fixed, open-fields-by-key T Keys Env [] (env\fields\ K env Fixed fields).

  pred open-fields-by-key i:term, i:list id, i:labels, i:list (pair id term),
      i:(labels -> list (pair id term) -> prop).
  open-fields-by-key (prod N Ty B) [K | Ks] Env Acc Done :- !,
    @pi-decl N Ty x\ open-fields-by-key (B x) Ks [pr x K | Env] [pr K Ty | Acc] Done.
  open-fields-by-key _ [] Env Acc Done :- Done Env {std.rev Acc}.

  % A remaining field is an instance when its projection is registered as one.
  pred field-mode i:term, i:constant, o:string.
  field-mode Ty P Mode :- mixin-head Ty (some Ref), !,
    if (coq.TC.db-for Ref Db, std.mem Db (tc-instance (const P) _))
      (Mode = " [instance]") (Mode = " [explicit]").
  field-mode _ _ " [Coercion]".

  % ---------------------------------------------------------------------
  % Structures.

  pred field-lines i:labels, i:list inductive, i:list comp, i:comp, o:list string.
  field-lines Env Parents Cs C [Line | Retired] :-
    C = comp _ Key History Head _ Ty,
    if (Head = none) (Mode = " [Coercion]")
      (if (auto-instance Cs C) (Mode = " [instance]") (Mode = " [explicit]")),
    type-text Env Parents Mode Key Ty Line,
    if (History = [_ | _]) (Retired = ["    Retired keys: " ^ {bracketed History}]) (Retired = []).

  pred print-struct i:list struct-parent, i:id, i:list id, i:list inductive, i:labels,
      i:list comp, i:list struct-conversion, i:list constant, i:list (pair inductive (list id)).
  print-struct Declared Name Params Parents Env Cs Views Packers Exports :-
    std.map Declared parent-label Names,
    Title is "Minks structure " ^ Name,
    if (Params = []) (Header = [Title])
      (ParamLine is "Parameters: " ^ {bracketed Params}, Header = [Title, ParamLine]),
    if (Names = []) (ParentLine = "Direct parents: none")
      (ParentLine is "Direct parents: " ^ {std.string.concat ", " Names}),
    std.map Cs (c\k\ sigma key class\ c = comp class key _ _ _ _, k = pr key class) Classes,
    (parent-classes Classes => std.map Cs (field-lines Env Parents Cs) FieldRows),
    std.map Views (v\l\ sigma ref mode label\ v = conversion _ _ ref mode,
      registration-label mode label,
      l is "  " ^ {coq.gref->id (const ref)} ^ " [" ^ label ^ "]") ViewLines,
    std.map Packers (p\l\ l is "  " ^ {coq.gref->id (const p)}) PackerLines,
    std.map Exports (e\l\ sigma export keys\ e = pr export keys,
      l is "  " ^ {coq.gref->id (indt export)} ^ " " ^ {bracketed keys}) ExportLines,
    section-lines "Conversions:" ViewLines Conversions,
    section-lines "Packing functions:" PackerLines Packing,
    section-lines "Relative interfaces:" ExportLines Interfaces,
    std.flatten [Header, [ParentLine, "Packed fields:"], {std.flatten FieldRows},
                 Conversions, Packing, Interfaces] Lines,
    coq.say {std.string.concat "\n" Lines}.

  pred inspect i:id, i:gref.
  inspect Name (indt I) :-
    mixin-bindings I Direct Bindings, !,
    print-mixin Name (indt I) Direct Bindings.
  inspect Name (indt I) :-
    mixin-combination (indt I) _ _ _ _, !,
    coq.env.indt I tt N _ _ _ _, std.map {std.iota N} (_\b\ b = none) Bindings,
    print-mixin Name (indt I) [] Bindings.
  inspect Name (indt I) :-
    metadata I (packed Declared _ Packers Exports), !,
    struct-views I Views, struct-ancestors Declared Parents,
    coq.env.typeof (indt I) Arity, parameter-names Arity Params,
    generic-context I (ps\cs\ sigma env params comps\
      std.map2 ps Params (x\n\p\ p = pr x {calc ("param:" ^ n)}) params,
      std.map cs (c\p\ sigma x k\ comp-var c x, comp-key c k, p = pr x k) comps,
      std.append comps params env,
      print-struct Declared Name Params Parents env cs Views Packers Exports).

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
       minks.print-key-reports Name Qualify Reports).
  main _ :- coq.error "Usage: Minks.Inspect Name.".
}}.
Elpi Accumulate Db minks.flat.db.
