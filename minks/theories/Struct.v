From elpi Require Import elpi.
From Minks Require Import
  Mixin
  Spec
  Component
  Selection
  Flat
  Resolve
  Relative
  KeyView.

(** * Declare structures

    Declarations combine previously generated parents with new mixins. *)

Elpi Command minks.struct.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate File minks.component.
Elpi Accumulate File minks.selection.
Elpi Accumulate File minks.flat.
Elpi Accumulate File minks.resolve.
Elpi Accumulate File minks.relative.
Elpi Accumulate File minks.keyview.
Elpi Accumulate lp:{{
  pred usage.
  usage :-
    coq.error "Usage: Minks.Struct Name [over key : baseType, ...]"
      "[extends Parent arg ..., ...]"
      "[with key | key : Mixin | old as new | [keys] : Export, ...]"
      "[exports Interface [key, ...], ...].".

  kind pending-slot type.
  type request id -> gref -> pending-slot.
  type rename id -> id -> pending-slot.
  type pending slot-binder -> term -> option (list id) -> pending-slot.

  % Rejoin parsed binders with elaborated heads in grammar order.
  % References and renames consume no term.
  pred field-terms i:list (pair slot-binder (option (list id))), i:list argument, o:list pending-slot.
  field-terms [] [] [].
  field-terms [pr (key-ref Raw) none | Fs] Args [request Key Origin | Slots] :- !,
    reference-key Raw Key Origin, field-terms Fs Args Slots.
  field-terms [pr (renamed-keys K N) none | Fs] Args [rename K N | Slots] :- !,
    field-terms Fs Args Slots.
  field-terms [pr Binder Deps | Fs] [trm M | Args] [pending Binder M Deps | Slots] :-
    field-terms Fs Args Slots.

  pred argument-label i:term, o:string.
  argument-label T Label :-
    coq.term->string T Text,
    if (coq.env.global _ T ; T = sort _) (Label = Text)
      (Label is "(" ^ Text ^ ")").

  % A registered mixin contributes its recorded dependencies through with.
  pred check-base i:term.
  check-base Ty :-
    if (mixin-head Ty (some Ref)) (coq.error "Use with for a registered mixin:" Ref) true.

  % The command passes the whole application so Rocq elaborates dependent
  % arguments, implicit conversions and holes at their expected types.
  pred resolve-parents i:list argument, o:list struct-parent, o:list (pair inductive term).
  resolve-parents [] [] [].
  resolve-parents [trm T | Ts] [named-parent I Labels | Ps] [pr I Applied | Named] :-
    if (head-ref T Ref, packed-ref Ref I)
      (if (Ref = indt I) (Applied = T) (coq.reduction.lazy.whd_all T Applied))
      (check-base T, coq.error "Expected a Minks structure after extends. Use over key :"
         {coq.term->string T} "to store a whole base."),
    coq.safe-dest-app T _ Args, std.map Args argument-label Labels,
    resolve-parents Ts Ps Named.

  % Recover the applied ancestor from the declared view's result,
  % including arguments invisible in the stored fields.
  pred ancestor-type i:inductive, i:term, i:inductive, o:(pair inductive term).
  ancestor-type I Ty Parent (pr Parent Result) :-
    struct-view I Parent C, view-result C Ty Result.

  % Read the instances of the parents and of their ancestors. Two paths to
  % the same declared ancestor must agree on its inputs.
  pred scope-parents i:list (pair inductive term), i:prop.
  scope-parents [] Goal :- Goal.
  scope-parents [pr I Ty | Rest] Goal :-
    if (parent-instance I Prior)
      (std.assert-ok! (coq.unify-eq Ty Prior) "Incompatible applications of a shared parent",
       scope-parents Rest Goal)
      (struct-spec I Ps _, struct-ancestors Ps Parents,
       std.map Parents (ancestor-type I Ty) More,
       parent-instance I Ty => scope-parents {std.append More Rest} Goal).

  % ---------------------------------------------------------------------
  % Merge: the fields of the direct parents, in order.

  % An explicitly renamed spelling wins over its original; among renamed
  % spellings the first parent wins. Every other spelling is retired.
  pred share-names i:id, i:list id, i:id, i:list id, o:id, o:list id.
  share-names CK CH K H NK NH :-
    if (CH = [_ | _]) (NK = CK) (if (H = [_ | _]) (NK = K) (NK = CK)),
    add-distinct {std.append [CK | CH] [K | H]} [] Spellings,
    std.filter Spellings (s\ not (s = NK)) NH.

  % Walk one parent telescope. Substitute each reused or new variable
  % into the next field type and return this branch in constructor order.
  pred merge-rows i:term, i:list (pair gref field-names), i:list comp, i:list term,
      i:(list comp -> list term -> prop).
  merge-rows _ [] Cs Xs K :- K Cs {std.rev Xs}.
  merge-rows (prod _ Ty Body) [R | Rows] Cs Xs K :-
    R = pr _ (field-names Key History), field-class R Class, mixin-head Ty Head,
    if (std.mem Cs C, C = comp Keys _ _ _ _ _, meets Keys Class)
      (merge-comp C Class Key History Ty Cs Shared, comp-var C X,
       merge-rows (Body X) Rows Shared [X | Xs] K)
      (coq.id->name Key Name,
       @pi-decl Name Ty x\
         merge-rows (Body x) Rows {std.append Cs [comp Class Key History Head x Ty]} [x | Xs] K).

  % Check dependency identity and conversion before choosing the shared
  % spelling. Replace the row in place to preserve its binding position.
  pred merge-comp i:comp, i:list identity, i:id, i:list id, i:term, i:list comp, o:list comp.
  merge-comp C Class Key History Ty Cs Shared :-
    C = comp _ CKey CHistory _ _ _,
    std.assert! (share-comp Cs C Class Ty (comp Merged _ _ Head X CTy))
      ("Incompatible definitions of component " ^ CKey),
    share-names CKey CHistory Key History NKey NHistory,
    std.map Cs (c\d\ if (c = C) (d = comp Merged NKey NHistory Head X CTy) (d = c)) Shared.

  % Components common to two or more direct parents come first.
  pred merge-parents i:list inductive, i:list comp, i:list (list term),
      i:(list comp -> list (list term) -> prop).
  merge-parents [] Cs Rev K :-
    std.rev Rev Branches,
    std.partition Cs (c\ sigma x\ comp-var c x, shared-var x Branches) Shared Rest,
    std.append Shared Rest Ordered, K Ordered Branches.
  merge-parents [P | Ps] Cs Rev K :-
    parent-instance P Ty, constructor-fields P Ty Fields, field-classes P Rows,
    merge-rows Fields Rows Cs [] (cs\xs\ merge-parents Ps cs [xs | Rev] K).

  pred shared-var i:term, i:list (list term).
  shared-var X [B | Bs] :-
    if (std.mem B X) (std.exists Bs (b\ std.mem b X)) (shared-var X Bs).

  % Check the combined layout after merging identities. A retired name on
  % one branch cannot name a distinct field on another.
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
  fits Dom Cs (comp _ _ _ Head _ Ty) :- mixin-head Dom Head, same-dependencies Cs Head Dom Ty.

  % Enumerate earlier fields for one omitted argument. Only fixed export
  % inputs reserve a field against reuse in the same tuple.
  pred choose i:param-role, i:option id, i:term, i:list comp, i:list term, o:term.
  choose ordinary _ _ Cs _ X :- std.mem Cs C, comp-var C X.
  choose witness _ Dom Cs _ X :- std.mem Cs C, fits Dom Cs C, comp-var C X.
  choose fixed Preferred Dom Cs Used X :-
    if (Preferred = some K, keyed Cs K C, fits Dom Cs C, comp-var C X, not (std.mem Used X))
      true (std.mem Cs C, fits Dom Cs C, comp-var C X, not (std.mem Used X)).

  % Substitute each choice into later domains. Leave typechecking to the
  % complete application so Rocq sees all dependent arguments.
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
    beta Raw Ty.

  pred typecheck-arguments i:term, i:list term.
  typecheck-arguments Head Args :- coq.mk-app Head Args Ty, coq.typecheck-ty Ty _ ok.

  % Written lists select a single tuple, including an explicit empty
  % list. For an omitted list require a unique legal assignment of
  % fields.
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

  % Show the supplied arity for a written list or the first two competing
  % tuples for an ambiguous inferred application.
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

  % Resolve keys independently of projection aliases. An unnamed batch
  % keeps the export's source identities in residual field order.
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

  % Bind one checked field for both written and recovered telescopes.
  pred bind-field i:id, i:list identity, i:term, i:list comp, i:(list comp -> term -> prop).
  bind-field Key Class Ty Cs K :-
    std.assert-ok! (coq.typecheck-ty Ty _) ("Ill-typed component " ^ Key),
    mixin-head Ty Head, coq.id->name Key Name,
    @pi-decl Name Ty x\ K {std.append Cs [comp Class Key [] Head x Ty]} x.

  pred add-batch i:term, i:list (pair id (option gref)), i:list comp, i:(list comp -> prop).
  add-batch _ [] Cs K :- K Cs.
  add-batch (prod _ Ty B) [pr Key Source | Bs] Cs K :-
    source-class Source Class,
    bind-field Key Class Ty Cs (cs\x\ add-batch (B x) Bs cs K).

  % Match the entire written header positionally. Only the preceding
  % parameters can come from the Section, in declaration order. An open
  % assumption still names its own variable until discharge.
  pred key-args i:list (option implicit_kind), i:list constant,
      i:list header-binder, i:term, o:list term.
  key-args [] _ [] _ [].
  key-args [some Kind | Ks] _ [binder _ Kind _ X | H] (prod _ _ B) [X | Xs] :-
    key-args Ks [] H (B X) Xs.
  key-args [Mode | Ks] Vars H (prod N _ B) [X | Xs] :-
    std.length Ks Count, std.length H Written, Count >= Written,
    std.appendR _ [V | Rest] Vars,
    if (Mode = none) (coq.name->id N Name, coq.gref->id (const V) Name) true,
    X = global (const V),
    key-args Ks Rest H (B X) Xs.

  pred open-inputs i:list term, i:term, o:term.
  open-inputs [] T T.
  open-inputs [X | Xs] (prod _ Dom B) T :-
    coq.typecheck X Actual ok, coq.unify-eq Dom Actual ok,
    open-inputs Xs (B X) T.

  pred key-inputs i:id, i:list (option implicit_kind), i:term, o:term.
  key-inputs Key Modes T Fields :-
    local-header H, coq.env.section-variables Section,
    std.filter Section (v\ coq.env.const-body v none) Vars,
    std.findall (key-args Modes Vars H T _) Rows,
    % Check in the declaration's universe context, retaining only the
    % constraints of the unique match.
    std.map Rows (r\xs\ r = key-args _ _ _ _ xs) Candidates,
    std.filter Candidates (xs\ not (not (open-inputs xs T _))) Matches,
    if (Matches = [Args]) (open-inputs Args T Fields)
      (if (Matches = []) (Reason = "No matching parameters for")
         (Reason = "Ambiguous parameters for"),
       coq.error Reason Key "in this context. Supply a matching header or a typed entry with explicit inputs.").

  % An implicitly added dependency may itself be requested later.
  % Distinguish it from a parent field and from a written binding.
  pred implied i:term.

  % Insert a missing identity once. An existing field may have a
  % different local spelling, but must have the same dependent type.
  pred supply-field i:key-identity, i:term, i:list comp, i:(list comp -> term -> prop).
  supply-field (pr P Key) Ty Cs K :-
    if (class-comp Cs [origin P] C)
      (C = comp _ _ _ Head X Old,
       if (compatible Cs Head Old Ty) true (coq.error "Incompatible dependency:" Key),
       K Cs X)
      (require-fresh Cs Key,
       bind-field Key [origin P] Ty Cs (cs\x\ implied x => K cs x)).

  % The descriptor already orders the transitive dependencies. Substitute
  % each selected field before opening the next dependent type.
  pred supply-deps i:list key-identity, i:term, i:list comp, i:(list comp -> term -> prop).
  supply-deps [] Ty Cs K :- K Cs Ty.
  supply-deps [D | Ds] (prod _ Ty Tail) Cs K :-
    supply-field D Ty Cs (cs\x\ supply-deps Ds (Tail x) cs K).

  % Specialize a virtual mixin's constructor and introduce its residual
  % telescope. A primitive mixin uses the same insertion path with one
  % field.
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

  % Process entries in scope order. Renaming preserves the variable and
  % origin. Every insertion checks freshness before extending the
  % context.
  pred add-entries i:list pending-slot, i:list comp, i:list local-row, i:list id,
      i:(list comp -> list local-row -> list id -> prop).
  add-entries [] Cs Ls Rs K :- K Cs Ls Rs.
  add-entries [request Key Origin | Slots] Cs Ls Rs K :-
    std.assert! (key-descriptor Origin (triple _ (quadruple Id Modes _ Deps) T))
      ("Missing component descriptor for " ^ Key),
    Id = pr Origin Original, key-inputs Key Modes T Fields,
    if (Key = Original) (Next = Slots) (Next = [rename Original Key | Slots]),
    supply-deps Deps Fields Cs (cs\ty\
      supply-field Id ty cs (all\x\
        if (implied x, not (std.mem Ls (local-row x _ _ _)), keyed all Original _)
          true (coq.error "Component already present or retired:" Key),
        add-entries Next all [local-row x Original (some Origin) none | Ls] Rs K)).
  add-entries [rename Old New | Slots] Cs Ls Rs K :-
    require-fresh Cs New,
    if (keyed Cs Old C) true (coq.error "No current field named" Old),
    C = comp A _ H M X T,
    std.map Cs (c\d\ if (c = C) (d = comp A New [Old | H] M X T) (d = c)) Renamed,
    add-entries Slots Renamed Ls [New | Rs] K.
  add-entries [pending (base-key Raw) T none | Slots] Cs Ls Rs K :- !,
    binding-key Raw Key Source, require-fresh Cs Key,
    % Expose the type head for validation and coercion registration
    % without unfolding named bases.
    (@redflags! coq.redflags.betaiotazeta => coq.reduction.lazy.whd T Ty),
    check-base Ty,
    Bindings = [pr Key Source],
    add-batch (prod `_` Ty _\ sort prop) Bindings Cs
      (cs\ added-entry Slots Cs cs Bindings [] Ls Rs K).
  add-entries [pending Binder Head Selection | Slots] Cs Ls Rs K :-
    entry-names Binder Head Bindings Projections,
    std.fold Bindings [] (b\seen\out\ sigma k\ b = pr k _,
      if (std.mem seen k) (coq.error "Component key is already in use or retired:" k)
        (require-fresh Cs k), out = [k | seen]) _,
    add-entry Head Selection Cs Bindings (cs\ added-entry Slots Cs cs Bindings Projections Ls Rs K).

  % Record only newly appended fields. Keep the initial key and
  % projection alias tied to the variable across later renames.
  pred added-entry i:list pending-slot, i:list comp, i:list comp,
      i:list (pair id (option gref)), i:list (pair id id), i:list local-row, i:list id,
      i:(list comp -> list local-row -> list id -> prop).
  added-entry Slots Before After Bindings Projections Ls Rs K :-
    std.drop {std.length Before} After New,
    std.map2 New Bindings (c\b\l\ sigma x k s p\ comp-var c x, b = pr k s,
      if (std.mem Projections (pr k p)) (l = local-row x k s (some p)) (l = local-row x k s none)) Rows,
    add-entries Slots After {std.append Ls Rows} Rs K.

  % ---------------------------------------------------------------------
  % Resolve bases, inherited fields and written entries in one scope.
  % Keep their bound variables live until the declaration is registered.

  pred resolve-layout i:list inductive, i:list pending-slot,
      i:(list (list term) -> list comp -> list local-row -> list id -> prop).
  resolve-layout FlatParents Slots K :-
    std.partition Slots (s\ s = pending (base-key _) _ _) Bases Entries,
    add-entries Bases [] [] [] (bases\rows\_\
      merge-parents FlatParents [] [] (inherited\branches\
        sigma initial fixed scopes\
        std.append bases inherited initial, distinct-spellings initial,
        % A bare export fixes the base tuple and the shared inherited fields.
        std.map bases comp-var fixed,
        if (branches = []) (scopes = [fixed])
          (std.map branches (b\s\ std.append fixed b s) scopes),
        add-entries Entries initial rows [] (K scopes))).

  % ---------------------------------------------------------------------
  % Key registration and Section discharge.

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
      (Local = [Key], Decl = some Key, coq.gref->path P Path,
       if (recorded-origin Q (some Key) Prior, coq.gref->path Q Path)
         (resolve-identity P Prior Id)
         (Id = pr P Key))
      (Decl = none,
       std.assert! (projection-identity Source Id) "Missing source component identity"),
    Row = registered-origin P Decl Id,
    record-fact Row,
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
      record-fact (registered-header I N Kinds)),
    recheck-layout I Kinds.

  % Compare local reuses with their first declarations and save their
  % positions for replay. Flattened fields retain their parent's origin.
  pred check-reuses i:inductive, i:pair (list implicit_kind) (list key-identity),
      i:list gref, i:list key-identity, i:list (pair (pair id gref) (list id)), i:int.
  check-reuses _ _ [] [] [] _.
  check-reuses I Context [P | Ps] [pr Origin _ | Fields] [pr (pr Name _) Local | Rows] Index :-
    if (P = Origin ; Local = []) true
      (first-entry Origin Entry, minks.check-key Name Entry (pr I (pr Index Context)),
       record-fact (reused-slot I Index Name)),
    Next is Index + 1, check-reuses I Context Ps Fields Rows Next.

  % Resolve all origins before comparing any field so each descriptor can
  % follow its dependencies through the complete layout.
  pred register-layout i:inductive, i:list gref, i:list (pair (pair id gref) (list id)), i:prop.
  register-layout I Ps Rows Continue :-
    with-origins Ps Rows (
      std.map Ps projection-identity Fields, distinct-origins Fields,
      minks.header-kinds I Kinds, std.length Kinds N, Header = registered-header I N Kinds,
      record-fact Header,
      registered-header I N Kinds => (check-reuses I (pr Kinds Fields) Ps Fields Rows 0, Continue)).

  pred register-keys i:inductive, i:list comp, i:list local-row, i:prop.
  register-keys I Cs Locals Continue :-
    minks.stored-projections I Ps,
    std.map2 Cs Ps (key-row Locals) Rows,
    register-layout I Ps Rows Continue.

  % ---------------------------------------------------------------------
  % Generate views and relative exports against the completed record.

  typeabbrev export-request (pair id (option (list id))).

  pred save-view i:struct-conversion.
  save-view (conversion Source Target Ref) :-
    record-fact (recorded-view Source Target Ref).

  pred field-row i:comp, o:field-names.
  field-row (comp _ Key History _ _ _) (field-names Key History).

  % A bare export fixes the components common to all direct parents.
  pred export-keys i:list (list term), i:list comp, i:option (list id), o:list id.
  export-keys _ _ (some Keys) Keys :- !.
  export-keys [] _ none [] :- !.
  export-keys Branches Cs none Keys :-
    std.map-filter Cs (c\k\ sigma x\ comp-var c x,
      std.forall Branches (b\ std.mem b x), comp-key c k) Keys.

  % Compute the default selection only for a bare export. Pass an
  % explicit empty selection unchanged to Relative.
  pred declare-export i:id, i:inductive, i:list comp, i:list inductive,
      i:list struct-conversion, i:list (list term), i:export-request,
      o:pair inductive (list id).
  declare-export Name I Cs Ancestors Views Branches (pr Label Selection) (pr Interface Fixed) :-
    export-keys Branches Cs Selection Keys,
    std.assert! (@keep-alg-univs! =>
      generate-relative Name I Cs Ancestors Views Label Keys Interface Fixed)
      ("Could not generate relative interface " ^ Label).

  % Expose the layout provisionally for view generation. Pass the new
  % views to exports and publish the structure with its packers and
  % interfaces.
  pred register-structure i:id, i:list struct-parent, i:list (list term), i:list inductive,
      i:list inductive, i:list comp, i:list export-request, i:inductive, i:prop.
  register-structure Name Applications Branches Parents Ancestors Cs Exports I Continue :-
    std.map Cs field-row Names,
    (declared (indt I) (packed Applications Names [] []) => (
      std.assert! (generate-views Name Parents Ancestors Cs I Views Packers)
        "Could not generate the structure",
      std.forall Views save-view,
      family-global I (indt I) ChildTy,
      (parent-instance I ChildTy =>
        std.map Exports (declare-export Name I Cs Ancestors Views Branches) Interfaces))),
    Data = packed Applications Names Packers Interfaces,
    record-fact (declared (indt I) Data),
    % Later records in the same command can already use these rows.
    coq.env.current-path Here,
    declared (indt I) Data => flat-structure Here I => with-views Views Continue.

  pred with-views i:list struct-conversion, i:prop.
  with-views [] K :- K.
  with-views [conversion S T C | Vs] K :- recorded-view S T C => with-views Vs K.

  % A generated record uses the same header, origin registration,
  % hierarchy and Section replay. Only a written declaration starts
  % a key-view pass.
  pred pack-minimal i:id, i:list comp, i:(inductive -> list gref -> prop).
  pack-minimal Name Cs K :-
    declare-packed Name [] Cs [] I Args,
    register-keys I Cs [] (
      minimal-layout I => active-family I Args =>
        register-structure Name [] [] [] [] Cs [] I (K I {minks.stored-projections I})).

  % ---------------------------------------------------------------------
  % Command pipeline. Resolve the header and parents before opening
  % the component context. Register its keys before generating views.

  % Reject a duplicate primary path before record generation. Once the
  % projections exist, attach identities and aliases before building
  % maps.
  pred declare-layout i:id, i:list struct-parent, i:list inductive, i:list inductive,
      i:list (list term), i:list comp, i:list local-row, i:list id,
      i:list export-request.
  declare-layout Name Applications FlatParents All Branches Cs Locals Renames Exports :-
    std.forall Exports (e\ sigma ks\
      if (e = pr _ (some ks)) (std.forall ks (k\ if (keyed Cs k _) true (require-fresh Cs k))) true),
    add-distinct FlatParents [] ParentsRev, std.rev ParentsRev Parents,
    std.map-filter Locals (l\p\ sigma x f\ l = local-row x _ _ (some f), p = pr x f) Projections,
    if (primary-base Cs C, head-ref {comp-type C} (indt B), std.mem All B)
      (coq.error "The primary base is also a flattened ancestor:" B) true,
    declare-packed Name Parents Cs Projections I Args,
    register-keys I Cs Locals (
      active-family I Args =>
        register-structure Name Applications Branches FlatParents {std.rev All} Cs Exports I
          (publish-keys pack-minimal I Cs Renames)).

  % Split the input stream at the parent count from the grammar. Keep
  % every ancestor application in scope through layout and map
  % generation.
  pred declare-struct i:id, i:int, i:list argument.
  declare-struct Name Count Args :-
    if (std.split-at Count Args ParentArgs Rest,
        resolve-parents ParentArgs Applications Named,
        minks.struct-syntax (pr Fields Exports), field-terms Fields Rest Slots) true usage,
    struct-ancestors Applications Parents,
    scope-parents Named (
      std.assert! (ancestors Parents [] All) "Could not read the ancestors",
      resolve-layout Parents Slots (scopes\cs\locals\renames\
        declare-layout Name Applications Parents All scopes cs locals renames Exports)).

  % Bind written parameters before elaborating any input. Preserve their
  % declaration order, binder modes and named universe prefix.
  pred open-header i:arity, i:list header-binder, i:id, i:int.
  open-header (parameter N Kind Ty Rest) Rev ID Count :- !,
    coq.id->name N Name,
    @pi-decl Name Ty x\ open-header (Rest x) [binder N Kind Ty x | Rev] ID Count.
  open-header (arity _) Rev ID Count :-
    std.rev Rev H, struct-universes (upoly-decl Named _ _ _),
    (header-universes Named :- !) => (local-header H :- !) => (
      minks.struct-inputs Inputs, std.map Inputs (t\a\ a = trm t) Args,
      declare-struct ID Count Args).

  % At End the generalized parameters may make new structural views
  % available. Recheck keys and packer arguments before rediscovery.
  main [str "#discharged", str Name] :- !,
    coq.locate Name (indt I), coq.env.current-path Here,
    refresh-key-header I,
    refresh-relative-arguments Name I,
    flat-structure Here I, find-views I [] Views,
    register-covers Views, std.forall Views save-view.
  main [upoly-const-decl ID none Arity UD, int Count] :- !,
    struct-universes UD => open-header Arity [] ID Count.
  main _ :- usage.
}}.
Elpi Accumulate Db minks.flat.db.
