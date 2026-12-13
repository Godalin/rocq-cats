From elpi Require Import elpi.

(** * Structure specifications

    Store declarations by Rocq identity. A structure is read from its Rocq
    constructor as a context of components: each binder carries a
    component identity, and its type refers to earlier binders. *)

Declare ML Module "rocq-minks.plugin".

Elpi Db minks.flat.db lp:{{
  kind native-head type.
  type sort-head native-head.
  type ref-head gref -> native-head.

  % A relative interface: its packed base, fixed component keys, and the
  % remaining keys with the projections of the exporting structure.
  kind minks-export type.
  type relative-interface option inductive -> list id -> list (pair id constant) -> minks-export.

  kind struct-parent type.
  type native-parent native-head -> list id -> struct-parent.
  type named-parent inductive -> list id -> struct-parent.
  pred native-base i:native-head, o:inductive.

  kind view-registration type.
  type explicit-view, coercion-view, canonical-view,
    coercion-canonical-view view-registration.
  kind struct-conversion type.
  type conversion inductive -> inductive -> constant -> view-registration
    -> struct-conversion.

  % The names of a stored field: its key, retired spellings (newest first)
  % and the further origins merged into it by the native sharing rule.
  kind field-names type.
  type field-names id -> list id -> list gref -> field-names.

  kind declaration type.
  type relative minks-export -> declaration.
  type packed list struct-parent -> list field-names -> list constant ->
      list (pair inductive (list id)) -> declaration.
  typeabbrev role (option (option (pair id gref))).
  typeabbrev selection (pair gref (option (pair id gref))).
  type primitive list gref -> list (option selection) -> declaration.
  pred declared i:gref, o:declaration.
  pred recorded-view i:inductive, o:inductive, o:constant, o:view-registration.
  % Projection to canonical origin. The optional declaration name also
  % allows local registrations of the same module key to find its first field.
  % A field identity carries its canonical origin, whether it is named,
  % and the original spelling (also available for native slots).
  typeabbrev key-identity (pair gref (pair bool id)).
  :index (1 2)
  pred registered-origin o:gref, o:option id, o:key-identity.
  typeabbrev key-entry (pair inductive (pair int (pair (list implicit_kind) (list key-identity)))).
  % Owner, component identity, ordinary binding kinds, direct and transitive
  % dependencies, and the current field type closed over that context.
  typeabbrev key-description (triple inductive
    (quadruple key-identity (list (option implicit_kind)) (list key-identity) (list key-identity)) term).
  pred reused-slot i:inductive, o:int, o:id.
  pred registered-header i:inductive, o:int, o:list implicit_kind.
  typeabbrev module-info (pair declaration (list struct-conversion)).
  pred field-alias i:id, o:constant.
  pred flat-structure i:list string, o:inductive.
}}.

Elpi File minks.spec lp:{{
  % ---------------------------------------------------------------------
  % Registry: declarations, component identities and visible keys.

  % Only regular Elpi clauses hold declaration data. A qualified lookup
  % reads the same rows in the defining module's scope.
  pred recorded-views i:inductive, o:list struct-conversion.
  recorded-views I Views :-
    std.findall (recorded-view I _ _ _) Rows,
    std.map Rows (r\v\ sigma t c m\ r = recorded-view I t c m,
      v = conversion I t c m) Views.

  minks.local-info (indt I) (pr Data Views) :-
    declared (indt I) Data, recorded-views I Views.

  % Construction can assume extra origins before the command publishes their names.
  pred recorded-origin o:gref, o:option id, o:key-identity.
  recorded-origin P Name Id :- registered-origin P Name Id.

  pred visible-key i:id, o:gref.
  visible-key Key P :- registered-origin P (some Key) _.

  minks.local-origin P Origin :- recorded-origin P _ Origin.

  pred stored-identity i:gref, o:key-identity.
  stored-identity P Id :- recorded-origin P _ Local, !, Id = Local.
  stored-identity (const P) Id :- minks.scoped-origin (const P) Id.

  % A functor argument can implement a formal origin with a reused field.
  pred projection-identity i:gref, o:key-identity.
  pred resolve-identity i:gref, i:key-identity, o:key-identity.
  projection-identity P Id :- stored-identity P Local, resolve-identity P Local Id.
  resolve-identity P (pr P Key) Id :- !, Id = pr P Key.
  resolve-identity _ (pr Source _) Id :- projection-identity Source Id.

  pred projection-origin i:gref, o:gref.
  projection-origin P Origin :- projection-identity P (pr Origin _).

  pred minks.same-key i:gref, i:gref.
  minks.same-key P Q :- projection-origin P A, projection-origin Q B, A = B.

  minks.local-entry Origin (pr I (pr Index (pr Kinds Fields))) :-
    minks.stored-slot Origin (pr I Index),
    coq.env.indt I tt N _ _ _ _, registered-header I N Kinds,
    stored-identity Origin (pr Origin _), layout-identities I Fields.

  pred first-entry i:gref, o:key-entry.
  first-entry Origin Entry :- minks.local-entry Origin Local, !, Entry = Local.
  first-entry Origin Entry :- minks.scoped-entry Origin Entry.

  pred key-descriptor i:gref, o:key-description.
  key-descriptor Projection Description :-
    projection-origin Projection Origin, first-entry Origin Entry,
    minks.describe-entry Entry Description.

  % Validate the substituted declaration against the actual arguments'
  % first descriptors, rather than the descriptors of its formal modules.
  pred layout-identities i:inductive, o:list key-identity.
  layout-identities I Fields :- minks.stored-projections I Ps, std.map Ps projection-identity Fields.

  pred recheck-layout i:inductive, i:list implicit_kind.
  recheck-layout I Kinds :-
    layout-identities I Fields, distinct-origins Fields,
    std.findall (reused-slot I _ _) Reuses,
    std.forall Reuses (r\ sigma index name origin first\
      r = reused-slot _ index name, std.nth index Fields (pr origin _),
      first-entry origin first, minks.check-key name first (pr I (pr index (pr Kinds Fields)))).

  pred distinct-origins i:list key-identity.
  distinct-origins Fields :-
    std.fold Fields [] (field\seen\out\ sigma origin\ field = pr origin _,
      std.assert! (not (std.mem seen origin)) "A structure cannot store the same component identity twice.",
      out = [origin | seen]) _.

  minks.recheck-layout (indt I) tt :-
    coq.env.indt I tt N _ _ _ _,
    registered-header I N Kinds, recheck-layout I Kinds.

  minks.owned-key (pr MP Key) P :-
    visible-key Key P, coq.gref->path P {coq.modpath->path MP}.

  % A path still under construction can already contribute visible rows.
  % Resolve closed paths using Rocq's module names, including module aliases.
  pred qualified-key i:list string, i:id, o:gref.
  qualified-key Prefix K P :-
    std.string.concat "." Prefix Name, coq.locate-all Name Matches,
    if (std.mem Matches (loc-modpath MP))
      (if (minks.owned-key (pr MP K) P) true (minks.scoped-key (pr MP K) P))
      (visible-key K P, coq.gref->path P Path, std.appendR _ Prefix Path,
       coq.env.current-path Here, std.appendR Path _ Here).

  pred lookup-key i:id, o:id, o:list string, o:list gref.
  lookup-key Name Short Prefix Keys :-
    rex.split "[.]" Name Parts, std.rev Parts [Short | Rev], std.rev Rev Prefix,
    if (Prefix = [])
      (coq.env.current-path Here,
       if (visible-key Short P, coq.gref->path P Here) (Keys = [P])
         (std.findall (visible-key Short _) Rows,
          std.map Rows (r\p\ r = visible-key Short p) Keys))
      (if (qualified-key Prefix Short P) (Keys = [P]) (Keys = [])).

  pred binding-key i:id, o:id, o:option gref.
  binding-key Name Short Source :-
    lookup-key Name Short Prefix Keys,
    if (Keys = [P]) (Source = some P)
      (if (Keys = [])
         (if (Prefix = []) (Source = none) (coq.error "Unknown Minks key:" Name))
         (coq.error "Ambiguous Minks key; qualify its module:" Short Keys)).

  pred metadata i:inductive, o:declaration.
  metadata I Data :- declared (indt I) Local, !, Data = Local.
  metadata I Data :- minks.scoped-info (indt I) (pr Data _).

  pred struct-spec i:inductive, o:list struct-parent, o:list field-names.
  struct-spec I Parents Names :- metadata I (packed Parents Names _ _).

  pred struct-views i:inductive, o:list struct-conversion.
  struct-views I Vs :- declared (indt I) _, !, recorded-views I Vs.
  struct-views I Vs :- minks.scoped-info (indt I) (pr (packed _ _ _ _) Vs).

  pred struct-view i:inductive, i:inductive, o:constant, o:view-registration.
  struct-view I T C M :- struct-views I Views, std.mem Views (conversion I T C M).

  pred struct-ancestors i:list struct-parent, o:list inductive.
  struct-ancestors Ps Is :-
    std.map-filter Ps (p\i\ p = named-parent i _, struct-spec i _ _) Is.

  pred ancestors i:list inductive, i:list inductive, o:list inductive.
  ancestors [] Seen Seen.
  ancestors [P | Parents] Seen All :-
    if (std.mem Seen P) (ancestors Parents Seen All) (
      struct-spec P Ps _, struct-ancestors Ps More,
      ancestors More [P | Seen] Next,
      ancestors Parents Next All).

  % Registered mixins with their parameter roles, padded for parameters
  % that Section discharge added before the declared ones.
  pred mixin-bindings i:inductive, o:list gref, o:list (option selection).
  mixin-bindings I Parents Bindings :-
    metadata I (primitive Parents Stored),
    coq.env.indt I tt N _ _ _ _,
    Extra is N - {std.length Stored},
    std.assert! (Extra >= 0) "A registered mixin has fewer parameters than its declared roles",
    std.map {std.iota Extra} (_\r\ r = none) Prefix, std.append Prefix Stored Bindings.

  pred mixin-combination i:gref, o:option inductive, o:list id,
      o:list (pair id constant), o:constructor.
  mixin-combination (indt I) Base Fixed Remaining Ctor :-
    metadata I (relative (relative-interface Base Fixed Remaining)),
    coq.env.indt I tt _ _ _ [Ctor] _.

  % ---------------------------------------------------------------------
  % Checked contexts.

  % An identity atom. A key is identified by its canonical origin. While
  % one Mixin declaration is planned, an unkeyed witness requirement is
  % identified by its mixin head: attaching it to a component records the
  % sharing chosen by that plan. Such atoms are never stored.
  kind identity type.
  type origin gref -> identity.
  type bare gref -> identity.

  % A component: identity class (empty for a key introduced by the current
  % declaration), current key, retired spellings (newest first), registered
  % mixin head (none for a native field), bound variable, and type over the
  % parameters and earlier variables.
  kind comp type.
  type comp list identity -> id -> list id -> option gref -> term -> term -> comp.

  pred comp-var i:comp, o:term.
  comp-var (comp _ _ _ _ X _) X.
  pred comp-key i:comp, o:id.
  comp-key (comp _ K _ _ _ _) K.
  pred comp-type i:comp, o:term.
  comp-type (comp _ _ _ _ _ T) T.
  pred comp-spellings i:comp, o:list id.
  comp-spellings (comp _ K H _ _ _) [K | H].

  % The global head of a type, read without checking its universe instance.
  pred head-ref i:term, o:gref.
  head-ref T Ref :- coq.safe-dest-app T H _, (H = global R ; H = pglobal R _), !, Ref = R.

  % The mixin head of a field type, when it is a registered mixin.
  pred mixin-head i:term, o:option gref.
  mixin-head Ty Out :-
    head-ref Ty (indt I),
    metadata I Data, (Data = primitive _ _ ; Data = relative _), !, Out = some (indt I).
  mixin-head _ none.

  pred keyed i:list comp, i:id, o:comp.
  keyed Cs K C :- std.mem Cs C, comp-key C K, !.

  pred with-var i:list comp, i:term, o:comp.
  with-var Cs X C :- std.mem Cs C, comp-var C X, !.

  % The components that a term mentions, in context order.
  pred comp-deps i:list comp, i:term, o:list term.
  comp-deps Cs T Xs :-
    std.map-filter Cs (c\x\ comp-var c x, occurs x T) Xs.

  % Two uses of a mixin component depend on the same components. A native
  % field has no component dependencies to compare.
  pred same-dependencies i:list comp, i:option gref, i:term, i:term.
  same-dependencies Cs Head A B :-
    if (Head = some _) (comp-deps Cs A D, comp-deps Cs B D) true.

  % Identity of the dependencies, then Rocq conversion.
  pred compatible i:list comp, i:option gref, i:term, i:term.
  compatible Cs Head A B :- same-dependencies Cs Head A B, coq.unify-eq A B ok.

  % Share component C of Cs with a use of type Ty and identities Added. The
  % use must be compatible with C; the shared component keeps C's variable,
  % type and names and adds the new identities after C's own. The caller
  % chooses C, renames it if needed and replaces it in its context.
  pred share-comp i:list comp, i:comp, i:list identity, i:term, o:comp.
  share-comp Cs (comp Class Key History Head X Old) Added Ty
      (comp Union Key History Head X Old) :-
    compatible Cs Head Old Ty,
    std.filter Added (i\ not (std.mem Class i)) New, std.append Class New Union.

  % Bind the context variables of Cs as products around Tail.
  pred close-comps i:list comp, i:(pred i:comp, o:name), i:term, o:term.
  close-comps [] _ T T.
  close-comps [C | Cs] Name T (prod N Ty Rest) :-
    comp-var C X, comp-type C Ty, Name C N,
    pi y\ sigma cs t\ ((copy X y :- !) => (std.map Cs copy-comp cs, copy T t)),
      close-comps cs Name t (Rest y).

  pred copy-comp i:comp, o:comp.
  copy-comp (comp A K H M X T) (comp A K H M X U) :- copy T U.

  pred spelled i:list comp, i:id.
  spelled Cs K :- std.exists Cs (c\ std.mem {comp-spellings c} K).

  pred require-fresh i:list comp, i:id.
  require-fresh Cs K :-
    if (spelled Cs K) (coq.error "Component key is already in use or retired:" K) true.

  % Substitute variables by terms.
  pred subst i:list (pair term term), i:term, o:term.
  subst Env T U :-
    std.map Env (p\c\ sigma x t\ p = pr x t, c = (copy x t :- !)) Hyps,
    Hyps => copy T U.

  % Record a fact in the Minks database for later commands.
  pred record-fact i:prop.
  record-fact Fact :- coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ Fact).

  % Eliminate applied lambdas, keeping named heads.
  pred beta i:term, o:term.
  beta T U :- (@redflags! coq.redflags.beta => coq.reduction.lazy.norm T U).

  pred add-distinct i:list A, i:list A, o:list A.
  add-distinct Xs Acc Result :-
    std.fold Xs Acc (x\a\b\ if (std.mem a x) (b = a) (b = [x | a])) Result.

  % The identity classes of the stored fields of a structure.
  pred field-classes i:inductive, o:list (pair gref field-names).
  field-classes I Rows :-
    struct-spec I _ Names, minks.stored-projections I Ps,
    std.assert! (std.map2 Ps Names (p\n\r\ r = pr p n) Rows)
      ("Inconsistent field metadata in " ^ {coq.gref->id (indt I)}).

  pred field-class i:pair gref field-names, o:list identity.
  field-class (pr P (field-names _ _ Extra)) [origin Origin | Classes] :-
    projection-origin P Origin, std.map Extra (o\i\ i = origin o) Classes.

  % The stored part of an identity class.
  pred class-origins i:list identity, o:list gref.
  class-origins Class Origins :-
    std.map Class (i\o\ std.assert! (i = origin o)
      "A declaration-local witness requirement cannot be stored") Origins.

  pred meets i:list identity, i:list identity.
  meets A B :- std.exists A (x\ std.mem B x).

  % The component of Cs whose identity class meets Class.
  pred class-comp i:list comp, i:list identity, o:comp.
  class-comp Cs Class C :- std.mem Cs C, C = comp K _ _ _ _ _, meets Class K, !.

  % Whole bases are values. Only the first is an implicit view.
  pred primary-base i:list comp, o:comp.
  primary-base [C | Cs] Base :-
    if (C = comp _ _ _ none _ _) (Base = C) (primary-base Cs Base).

  % The first component of each class head in the packed order is the
  % default instance of that class.
  pred auto-instance i:list comp, i:comp.
  auto-instance Cs (comp _ _ _ (some Ref) X _) :-
    coq.TC.class? Ref,
    std.filter Cs (c\ c = comp _ _ _ (some Ref) _ _) [comp _ _ _ _ X _ | _].

  % The context variables that supply the stored fields of I at the
  % instance Ty, found by component identity.
  pred map-into i:inductive, i:list comp, o:list term.
  map-into I Cs Xs :-
    field-classes I Rows,
    std.map Rows (r\x\ sigma class c\ field-class r class,
      std.assert! (class-comp Cs class c)
        ("Missing component of " ^ {coq.gref->id (indt I)}),
      comp-var c x) Xs,
    std.fold Xs [] (x\seen\out\ std.assert! (not (std.mem seen x))
      "Two fields of an ancestor select one component", out = [x | seen]) _.

  % Open the constructor fields of record I at the instance Ty as
  % components, introducing one variable per field.
  pred open-fields i:inductive, i:term, i:(list comp -> prop).
  open-fields I Ty K :-
    constructor-fields I Ty Fields, field-classes I Rows,
    open-rows Fields Rows [] K.

  pred constructor-fields i:inductive, i:term, o:term.
  constructor-fields I Ty Fields :-
    coq.safe-dest-app Ty Head Args, coq.env.indt I tt _ _ _ [K] _,
    if (Head = pglobal _ U) (@uinstance! U => coq.env.typeof (indc K) CtorTy)
      (coq.env.typeof (indc K) CtorTy),
    coq.subst-prod Args CtorTy Fields.

  pred open-rows i:term, i:list (pair gref field-names), i:list comp, i:(list comp -> prop).
  open-rows _ [] Acc K :- K {std.rev Acc}.
  open-rows (prod _ Ty Body) [R | Rows] Acc K :-
    R = pr _ (field-names Key History _), field-class R Class,
    mixin-head Ty Head, coq.id->name Key Name,
    @pi-decl Name Ty x\ open-rows (Body x) Rows [comp Class Key History Head x Ty | Acc] K.

  % Open the parameters of record I as variables, then its fields.
  pred generic-context i:inductive, i:(list term -> list comp -> prop).
  generic-context I K :-
    coq.env.typeof (indt I) Arity, coq.env.global (indt I) Head,
    open-parameters Arity Head [] (ps\ty\ open-fields I ty (K ps)).

  pred open-parameters i:term, i:term, i:list term, i:(list term -> term -> prop).
  open-parameters (prod N Ty Body) Head Acc K :- !,
    @pi-decl N Ty x\ open-parameters (Body x) Head [x | Acc] K.
  open-parameters (let _ _ V Body) Head Acc K :- !, open-parameters (Body V) Head Acc K.
  open-parameters _ Head Acc K :- std.rev Acc Ps, coq.mk-app Head Ps Ty, K Ps Ty.

  % ---------------------------------------------------------------------
  % Selection among legal candidates. A candidate lists the components it
  % introduces instead of sharing. Struct inputs need the unique legal
  % candidate; a Mixin takes the unique inclusion-maximal sharing.

  kind selection-policy type.
  type unique-legal, maximal-sharing selection-policy.

  kind choice-result type -> type.
  type chosen A -> choice-result A.
  type no-choice choice-result A.
  type ambiguous-choice list A -> choice-result A.

  pred fewer-fresh i:list B, i:list B.
  fewer-fresh A B :- not (A = B), std.forall A (h\ std.mem! B h).

  pred select-candidate i:selection-policy, i:list (pair (list B) A), o:choice-result A.
  select-candidate unique-legal Cs R :- winners Cs R.
  select-candidate maximal-sharing Cs R :-
    std.filter Cs (c\ sigma f\ c = pr f _,
      not (std.exists Cs (d\ sigma g\ d = pr g _, fewer-fresh g f))) Best,
    winners Best R.

  pred winners i:list (pair (list B) A), o:choice-result A.
  winners [] no-choice :- !.
  winners [pr _ X] (chosen X) :- !.
  winners Cs (ambiguous-choice Xs) :- std.map Cs (c\x\ c = pr _ x) Xs.

  % ---------------------------------------------------------------------
  % Ordinary parameters of the declaration being elaborated.

  kind header-binder type.
  type binder id -> implicit_kind -> term -> term -> header-binder.
  pred local-header o:list header-binder.
  local-header [].

  pred ordinary-binding o:id, o:term.
  ordinary-binding Name Var :-
    local-header H, std.mem H (binder Name _ _ Var).
  ordinary-binding Name (global (const C)) :-
    coq.env.section-variables Vars, std.mem Vars C, coq.gref->id (const C) Name.

  pred scope-parameters o:list id.
  scope-parameters Params :-
    std.findall (ordinary-binding _ _) Bindings,
    std.map Bindings (b\n\ b = ordinary-binding n _) Params.

  % ---------------------------------------------------------------------
  % Inspection.

  pred bracketed i:list string, o:string.
  bracketed Xs S :- S is "[" ^ {std.string.concat ", " Xs} ^ "]".

  pred parent-label i:struct-parent, o:id.
  parent-label (native-parent sort-head []) "Type".
  parent-label (native-parent (ref-head Ref) Args) Label :-
    coq.gref->id Ref Head, std.string.concat " " [Head | Args] Label.
  parent-label (named-parent I Args) Label :-
    coq.gref->id (indt I) Head, std.string.concat " " [Head | Args] Label.
}}.
