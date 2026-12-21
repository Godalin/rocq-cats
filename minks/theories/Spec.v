From elpi Require Import elpi.

(** * Structure specifications

    Store declarations by Rocq identity. A structure is read from its Rocq
    constructor as a context of components: each binder carries a
    component identity, and its type refers to earlier binders. *)

Declare ML Module "rocq-minks.plugin".

Elpi Db minks.flat.db lp:{{
  % A relative interface stores its base, fixed keys and remaining keys.
  % Each remaining key points back to the exporting structure for identity
  % and sharing. Read the interface's own projections from its Rocq record
  % when inspecting or registering hints.
  kind minks-export type.
  type relative-interface option inductive -> list id -> list (pair id constant) -> minks-export.

  kind struct-parent type.
  type named-parent inductive -> list id -> struct-parent.
  % Active coercions and canonicals belong to Rocq's tables.
  kind struct-conversion type.
  type conversion inductive -> inductive -> constant -> struct-conversion.

  % The current key and retired spellings, newest first.
  kind field-names type.
  type field-names id -> list id -> field-names.

  kind declaration type.
  type relative minks-export -> declaration.
  type packed list struct-parent -> list field-names -> list constant ->
      list (pair inductive (list id)) -> declaration.
  % Parent positions distinguish ordinary inputs (none), bare witnesses
  % (some none) and keyed witnesses (some (some ...)). A selection also
  % records the mixin head used to compare requirements.
  typeabbrev role (option (option (pair id gref))).
  typeabbrev selection (pair gref (option (pair id gref))).
  type primitive list gref -> list (option selection) -> declaration.
  pred declared i:gref, o:declaration.
  pred recorded-view i:inductive, o:inductive, o:constant.
  % Projection to canonical origin. The optional declaration name also
  % allows local registrations of the same module key to find its first field.
  typeabbrev key-identity (pair gref id).
  :index (1 2)
  pred registered-origin o:gref, o:option id, o:key-identity.
  typeabbrev key-entry (pair inductive (pair int (pair (list implicit_kind) (list key-identity)))).
  % Owner, component identity, ordinary binding kinds, direct and transitive
  % dependencies, and the current field type closed over that context.
  typeabbrev key-description (triple inductive
    (quadruple key-identity (list (option implicit_kind)) (list key-identity) (list key-identity)) term).
  % Remember which stored positions need another compatibility check on
  % discharge or substitution. Header modes are indexed by parameter
  % count.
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
    std.findall (recorded-view I _ _) Rows,
    std.map Rows (r\v\ sigma t c\ r = recorded-view I t c, v = conversion I t c) Views.

  minks.local-info (indt I) (pr Data Views) :-
    declared (indt I) Data, recorded-views I Views.

  % Construction can assume extra origins before the command publishes their names.
  pred recorded-origin o:gref, o:option id, o:key-identity.
  recorded-origin P Name Id :- registered-origin P Name Id.

  % Only named registrations participate in short-name lookup. Inherited
  % projections can carry an origin without introducing a local key.
  pred visible-key i:id, o:gref.
  visible-key Key P :- registered-origin P (some Key) _.

  minks.local-origin P Origin :- recorded-origin P _ Origin.

  % Read one link of the origin chain from local facts or the defining
  % module. A scoped lookup leaves the caller's imports unchanged.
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

  % Compare the ends of both origin chains, even if the projections have
  % different local spellings.
  pred minks.same-key i:gref, i:gref.
  minks.same-key P Q :- projection-origin P A, projection-origin Q B, A = B.

  minks.local-entry Origin (pr I (pr Index (pr Kinds Fields))) :-
    minks.stored-slot Origin (pr I Index),
    coq.env.indt I tt N _ _ _ _, registered-header I N Kinds,
    stored-identity Origin (pr Origin _), layout-identities I Fields.

  % Recover the first owner's slot, frozen header and layout. Missing
  % metadata is a lookup failure even when the Rocq types convert.
  pred first-entry i:gref, o:key-entry.
  first-entry Origin Entry :- minks.local-entry Origin Local, !, Entry = Local.
  first-entry Origin Entry :- minks.scoped-entry Origin Entry.

  % Ask the native bridge to close the original field type over its
  % current parameters and dependencies for Inspect.
  pred key-descriptor i:gref, o:key-description.
  key-descriptor Projection Description :-
    projection-origin Projection Origin, first-entry Origin Entry,
    minks.describe-entry Entry Description.

  % Resolve stored projections in constructor order. After a functor
  % application these origins point into the actual module arguments.
  pred layout-identities i:inductive, o:list key-identity.
  layout-identities I Fields :- minks.stored-projections I Ps, std.map Ps projection-identity Fields.

  % Rebuild the identity list before checking reused slots. Substitution
  % may have identified two formerly distinct module components.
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

  % An unqualified key in the current module shadows imported names.
  % Return all remaining matches for the caller to diagnose or display.
  pred lookup-key i:id, o:id, o:list string, o:list gref.
  lookup-key Name Short Prefix Keys :-
    rex.split "[.]" Name Parts, std.rev Parts [Short | Rev], std.rev Rev Prefix,
    if (Prefix = [])
      (coq.env.current-path Here,
       if (visible-key Short P, coq.gref->path P Here) (Keys = [P])
         (std.findall (visible-key Short _) Rows,
          std.map Rows (r\p\ r = visible-key Short p) Keys))
      (if (qualified-key Prefix Short P) (Keys = [P]) (Keys = [])).

  % Only a missing unqualified name introduces a fresh key. A qualified
  % name must select an existing declaration.
  pred binding-key i:id, o:id, o:option gref.
  binding-key Name Short Source :-
    lookup-key Name Short Prefix Keys,
    if (Keys = [P]) (Source = some P)
      (if (Keys = [])
         (if (Prefix = []) (Source = none) (coq.error "Unknown Minks key:" Name))
         (coq.error "Ambiguous Minks key; qualify its module:" Short Keys)).

  % Use the visible declaration first. Qualified access can retrieve the
  % same data from a closed module through Replay.
  pred metadata i:inductive, o:declaration.
  metadata I Data :- declared (indt I) Local, !, Data = Local.
  metadata I Data :- minks.scoped-info (indt I) (pr Data _).

  pred struct-spec i:inductive, o:list struct-parent, o:list field-names.
  struct-spec I Parents Names :- metadata I (packed Parents Names _ _).

  % Read outgoing maps independently of whether their coercions or
  % canonical entries are active in the caller's scope.
  pred struct-views i:inductive, o:list struct-conversion.
  struct-views I Vs :- declared (indt I) _, !, recorded-views I Vs.
  struct-views I Vs :- minks.scoped-info (indt I) (pr (packed _ _ _ _) Vs).

  pred struct-view i:inductive, o:inductive, o:constant.
  struct-view I T C :- declared (indt I) _, !, recorded-view I T C.
  struct-view I T C :- struct-views I Views, std.mem Views (conversion I T C).

  pred struct-ancestors i:list struct-parent, o:list inductive.
  struct-ancestors Ps Is :-
    std.map Ps (p\i\ p = named-parent i _) Is.

  % Visit each declared ancestor once. Discovered structural views do not
  % add parents to the inheritance graph.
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

  % Read the virtual expansion and the native constructor together so a
  % client can inherit components and rebuild the interface value.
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

  % The global head of a type, read without checking its universe instance.
  pred head-ref i:term, o:gref.
  head-ref T Ref :-
    coq.safe-dest-app T H _,
    (H = global R ; H = pglobal R _ ;
     H = primitive (proj P _), coq.env.primitive-projection? P C _, R = const C),
    !, Ref = R.

  % The mixin head of a field type, when it is a registered mixin.
  pred mixin-head i:term, o:option gref.
  mixin-head Ty Out :-
    head-ref Ty (indt I),
    metadata I Data, (Data = primitive _ _ ; Data = relative _), !, Out = some (indt I).
  mixin-head _ none.

  % Record a fact in the Minks database for later commands.
  pred record-fact i:prop.
  record-fact Fact :- coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ Fact).

  % The identity classes of the stored fields of a structure.
  pred field-classes i:inductive, o:list (pair gref field-names).
  field-classes I Rows :-
    struct-spec I _ Names, minks.stored-projections I Ps,
    std.assert! (std.map2 Ps Names (p\n\r\ r = pr p n) Rows)
      ("Inconsistent field metadata in " ^ {coq.gref->id (indt I)}).

  pred field-class i:pair gref field-names, o:list identity.
  field-class (pr P _) [origin Origin] :- projection-origin P Origin.

  % ---------------------------------------------------------------------
  % Ordinary parameters of the declaration being elaborated.

  kind header-binder type.
  type binder id -> implicit_kind -> term -> term -> header-binder.
  pred local-header o:list header-binder.
  local-header [].

  % Explicit arguments can refer to either the written header or Section
  % variables. Neither source introduces a component identity.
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
  parent-label (named-parent I Args) Label :-
    coq.gref->id (indt I) Head, std.string.concat " " [Head | Args] Label.
}}.
