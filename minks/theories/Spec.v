From elpi Require Import elpi.

(** * Structure specifications

    Store inheritance by Rocq identity. Each component key names one
    selected mixin and its dependencies within a structure. *)

Declare ML Module "rocq-minks.plugin".

Elpi Db minks.flat.db lp:{{
  kind component type.
  kind native-head type.
  type sort-head native-head.
  type ref-head gref -> native-head.
  kind field-kind type.
  type mixin-kind gref -> field-kind.
  type native-kind native-head -> field-kind.
  kind dependency type -> type.
  type leaf A -> dependency A.
  typeabbrev input (dependency id).
  kind scoped-term type.
  type scope-arg (term -> scoped-term) -> scoped-term.
  type scope-body term -> scoped-term.
  % The scoped Rocq body already contains its expression; only its captured leaves are external.
  type host-input scoped-term -> list A -> dependency A.
  type projection-input constant -> list (dependency A) -> dependency A.
  type slot id -> field-kind -> list input -> component.

  kind mixin-param type.
  type mixin-val mixin-param.
  kind argument-ref type.
  type position int -> argument-ref.
  type section-ref constant -> argument-ref.
  type mixin-dep gref -> list (dependency argument-ref) -> mixin-param.

  pred mixin-spec i:gref, o:list gref, o:list mixin-param.
  kind minks-export type.
  type relative-interface option inductive -> list component -> list component ->
      list constant -> minks-export.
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

  kind parent-field type.
  type inherited-field inductive -> id -> parent-field.
  kind field-info type -> type.
  type named-field A -> list id -> list parent-field -> field-info A.
  typeabbrev field-name-info (field-info id).
  kind declaration type.
  type relative minks-export -> declaration.
  type packed list struct-parent -> list (field-info component) ->
      list constant -> list (pair inductive (list id)) -> declaration.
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
  pred projection-app i:term, o:constant, o:list term.
  projection-app T C Args :-
    coq.safe-dest-app T Head Args, Args = [_ | _],
    coq.env.global (const C) Head, coq.env.projection? C _.

  pred parameter-index i:list term, i:term, o:int.
  parameter-index [X | _] X 0 :- !.
  parameter-index [_ | Vars] X N :-
    parameter-index Vars X M,
    N is M + 1.

  % A binder inside an open section is referenced directly until discharge.
  pred parameter-ref i:list term, i:term, o:argument-ref.
  parameter-ref Vars A (position I) :- parameter-index Vars A I, !.
  parameter-ref _ (global (const C)) (section-ref C) :-
    coq.env.section-variables Cs, std.mem Cs C.

  pred parameter-term i:list term, i:argument-ref, o:term.
  parameter-term Vars (position I) T :- std.nth I Vars T.
  parameter-term _ (section-ref C) (global (const C)).

  pred parameter-environment i:list term, o:list (pair term argument-ref).
  parameter-environment Vars Env :-
    std.map Vars (x\p\ sigma i\ parameter-index Vars x i, p = pr x (position i)) Local,
    coq.env.section-variables Cs,
    std.map Cs (c\p\ p = pr (global (const c)) (section-ref c)) Ambient,
    std.append {std.rev Local} Ambient Env.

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
      (if (minks.owned-key (pr MP K) P) true (minks.scoped-key MP K P))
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
  metadata I Data :- minks.scoped-info I (pr Data _).

  pred struct-spec i:inductive, o:list struct-parent, o:list component.
  struct-spec I Parents Cs :-
    metadata I (packed Parents Fields _ _), std.map Fields (f\c\ f = named-field c _ _) Cs.

  pred struct-views i:inductive, o:list struct-conversion.
  struct-views I Vs :- declared (indt I) _, !, recorded-views I Vs.
  struct-views I Vs :- minks.scoped-info I (pr (packed _ _ _ _) Vs).

  pred struct-view i:inductive, i:inductive, o:constant, o:view-registration.
  struct-view I T C M :- struct-views I Views, std.mem Views (conversion I T C M).

  pred mixin-bindings i:inductive, o:list gref, o:list (option selection).
  mixin-bindings I Parents Bindings :-
    metadata I (primitive Parents Stored),
    coq.env.indt I tt N _ _ _ _,
    Extra is N - {std.length Stored},
    std.assert! (Extra >= 0) "A registered mixin has fewer parameters than its declared roles",
    std.map {std.iota Extra} (_\r\ r = none) Prefix, std.append Prefix Stored Bindings.

  pred mixin-combination i:gref, o:option inductive, o:list component, o:list component,
      o:constructor, o:list constant.
  mixin-combination (indt I) Base Fixed Remaining Ctor Origins :-
    metadata I (relative (relative-interface Base Fixed Remaining Origins)),
    coq.env.indt I tt _ _ _ [Ctor] _.

  pred read-dependencies i:term, i:list term, i:list (option selection), o:list mixin-param.
  read-dependencies (let _ _ Value Body) Vars Bindings Params :- !,
    read-dependencies (Body Value) Vars Bindings Params.
  read-dependencies (sort _) _ [] [].
  read-dependencies (prod _ Ty Body) Vars [Binding | Bindings] [Param | Params] :-
    if (Binding = none) (Param = mixin-val) (
      coq.safe-dest-app Ty Head Args, coq.env.global (indt I) Head,
      metadata I Data, (Data = primitive _ _ ; Data = relative _),
      std.map Args (read-input (parameter-ref Vars) (parameter-environment Vars)) Refs, Param = mixin-dep (indt I) Refs),
    pi x\ read-dependencies (Body x) {std.append Vars [x]} Bindings Params.

  pred read-mixin i:gref, i:list (option selection), o:list mixin-param.
  read-mixin Ref Bindings Params :-
    coq.env.typeof Ref Raw,
    % Eliminate applied lambdas before recording dependencies; keep named heads.
    (@redflags! coq.redflags.beta => coq.reduction.lazy.norm Raw Ty),
    read-dependencies Ty [] Bindings Params.

  mixin-spec (indt I) [] Params :-
    mixin-combination (indt I) _ _ _ _ _, !,
    coq.env.indt I tt N _ _ _ _, std.map {std.iota N} (_\p\ p = mixin-val) Params.
  mixin-spec (indt I) Parents Params :-
    mixin-bindings I Parents Bindings, read-mixin (indt I) Bindings Params.

  pred mixin-head i:mixin-param, o:gref.
  mixin-head (mixin-dep Ref _) Ref.

  % Ordinary parameter references and field keys occupy disjoint namespaces.
  pred parameter-key i:id, o:id.
  parameter-key Name Key :- Key is "param:" ^ Name.
  kind header-binder type.
  type binder id -> implicit_kind -> term -> term -> header-binder.
  pred local-header o:list header-binder.
  local-header [].

  pred ordinary-binding o:id, o:term.
  ordinary-binding Name Var :-
    local-header H, std.mem H (binder Name _ _ Var).
  ordinary-binding Name (global (const C)) :-
    coq.env.section-variables Vars, std.mem Vars C, coq.gref->id (const C) Name.

  pred ordinary-input i:id, o:id, o:term.
  ordinary-input Name Key Var :- ordinary-binding Name Var, parameter-key Name Key.

  pred ambient-value i:id, o:term.
  ambient-value Key Var :- ordinary-binding Name Var, parameter-key Name Key.

  pred key-inputs i:list id, o:list input.
  key-inputs Keys Inputs :- std.map Keys (k\r\ r = leaf k) Inputs.

  pred argument-key i:list id, i:argument-ref, o:id.
  argument-key Keys (position I) K :- std.nth I Keys K.
  argument-key _ (section-ref C) K :- coq.gref->id (const C) Name, ordinary-input Name K _.

  pred map-input i:(pred i:A, o:B), i:dependency A, o:dependency B.
  map-input Map (leaf A) (leaf B) :- Map A B.
  map-input Map (projection-input C Args) (projection-input C Inputs) :-
    std.map Args (map-input Map) Inputs.
  map-input Map (host-input Expr Keys) (host-input Expr Mapped) :- std.map Keys Map Mapped.

  pred input-term i:list (pair id term), i:input, o:term.
  pred component-env o:list (pair id term).
  component-env [].
  pred same-input i:list (pair id term), i:input, i:input.
  same-input _ X X :- !.
  same-input Fields X Y :-
    input-keys X Xs, input-keys Y Ys,
    std.forall Xs (std.mem Ys), std.forall Ys (std.mem Xs),
    std.forall Xs (k\ (ambient-value k _ ; std.mem Fields (pr k _))),
    input-term Fields X T, input-term Fields Y U,
    coq.elaborate-skeleton T _ L ok, coq.elaborate-skeleton U _ R ok,
    coq.unify-eq L R ok.

  pred selected-witness i:list component, i:list (pair id term), i:gref, i:list input, o:id.
  selected-witness Cs Fields Ref Deps Key :-
    std.mem Cs (slot Key (mixin-kind Ref) Actual),
    std.forall2 Deps Actual (same-input Fields).
  selected-witness _ Fields _ _ Key :-
    std.mem Fields (pr Key _), ambient-value Key _.

  pred mixin-arguments i:list mixin-param, i:list component, i:list (pair id term),
      i:list id, o:list id.
  mixin-arguments [] _ _ Keys Keys.
  mixin-arguments [mixin-val | Params] Cs Fields Keys Args :-
    std.mem Fields (pr Key _),
    mixin-arguments Params Cs Fields {std.append Keys [Key]} Args.
  mixin-arguments [mixin-dep Ref Refs | Params] Cs Fields Keys Args :-
    std.map Refs (map-input (argument-key Keys)) Deps,
    selected-witness Cs Fields Ref Deps Key,
    mixin-arguments Params Cs Fields {std.append Keys [Key]} Args.

  pred field-type i:component, i:list (pair id term), o:term.

  pred compatible-field i:list (pair id term), i:field-kind, i:list input,
      i:field-kind, i:list input.
  compatible-field Env (mixin-kind Ref) Args (mixin-kind Ref) Other :-
    std.forall2 Args Other (same-input Env).
  compatible-field Env (native-kind A) Args (native-kind B) Other :-
    if (A = B, std.forall2 Args Other (same-input Env)) true (
      field-type (slot "" (native-kind A) Args) Env Left,
      field-type (slot "" (native-kind B) Other) Env Right,
      coq.unify-eq Left Right ok).

  pred available-component i:list component, o:id, i:field-kind, i:list input.
  available-component Cs Key Kind Deps :-
    std.mem Cs (slot Key Other Actual), component-env Env,
    compatible-field Env Kind Deps Other Actual.

  pred source-keys o:list (pair id id).

  pred translate-key i:list (pair id id), i:id, o:id.
  translate-key Mapping Key Actual :- std.mem Mapping (pr Key Actual), !.
  translate-key _ Key Key :- ambient-value Key _.

  pred input-keys i:input, o:list id.
  input-keys (leaf K) [K].
  input-keys (projection-input _ Args) Keys :- std.map Args input-keys Lists, std.flatten Lists Keys.

  input-keys (host-input _ Keys) Keys.

  pred input-text i:input, o:id.
  input-text (leaf K) K.
  input-text (projection-input C Args) Text :-
    coq.gref->id (const C) Name, std.map Args input-text Labels,
    Text is "(" ^ Name ^ " " ^ {std.string.concat " " Labels} ^ ")".

  input-text (host-input Expr Labels) Text :-
    print-scoped Expr Labels Body,
    Text is "(" ^ Body ^ ")".

  pred print-scoped i:scoped-term, i:list id, o:id.
  print-scoped (scope-body T) [] Text :- @ppall! => coq.term->string T Text.
  print-scoped (scope-arg Body) [Key | Keys] Text :-
    rex.replace "^param:" "" Key Label, coq.id->name Label Name,
    @pi-decl Name (sort prop) x\ print-scoped (Body x) Keys Text.

  % An explicit choice may name an ambient value; inference searches available components only.
  pred match-component i:option (list id), i:id, i:field-kind, i:list input,
      i:list component, i:list id, o:id, o:option (list id).
  match-component (some [K | Ks]) _ Kind Deps Available _ K (some Ks) :-
    (available-component Available K Kind Deps ; ambient-value K _).
  match-component none Key Kind Deps Available Used Actual none :-
    if (source-keys Names, std.mem Names (pr Key Original),
        available-component Available Original Kind Deps, not (std.mem Used Original))
      (Actual = Original) (available-component Available Actual Kind Deps).

  pred mapped-components i:list component, i:option (list id), i:list component,
      i:list (pair id id), i:list id, o:list id.
  mapped-components [] Selection _ _ _ [] :- (Selection = none ; Selection = some []).
  mapped-components [slot Key Kind Deps | Cs] Selection Available Mapping Used [Actual | Args] :-
    std.map Deps (map-input (translate-key Mapping)) ActualDeps,
    match-component Selection Key Kind ActualDeps Available Used Actual Tail,
    not (std.mem Used Actual),
    mapped-components Cs Tail Available [pr Key Actual | Mapping] [Actual | Used] Args.

  pred print-mixin i:id, i:gref, i:list gref, i:list mixin-param.
  print-mixin Name Ref Direct Params :-
    std.map Direct coq.gref->id Parents,
    Title is "Minks mixin " ^ Name,
    Dependencies is "Direct dependencies: [" ^ {std.string.concat ", " Parents} ^ "]",
    Order is "Parameter order: " ^ {term_to_string Params},
    combination-lines Ref Extra,
    coq.say {std.string.concat "\n" [Title, Dependencies, Order | Extra]}.

  % Re-read the discharged constructor: Rocq can generalize different
  % section inputs for a component class and its enclosing record.
  pred input-label i:list (pair term id), i:term, o:id.
  input-label Inputs Arg Label :- std.mem Inputs (pr Arg Label), !.
  input-label _ Var Key :- ordinary-binding Name Var, parameter-key Name Key.

  % Abstract exactly the selected inputs that occur in the host term. Rocq
  % supplies the entire body, including coercions and their implicit inputs.
  pred scope-term i:list (pair term A), i:term, o:scoped-term, o:list A.
  scope-term [] T (scope-body Body) [] :- copy T Body.
  scope-term [pr Var Key | Rest] T Expr Args :-
    if (pi marker\ sigma body\ ((copy Var marker :- !) => copy T body), occurs marker body)
      (Expr = scope-arg Body, Args = [Key | More],
       pi x\ (copy Var x :- !) => scope-term Rest T (Body x) More)
      (scope-term Rest T Expr Args).

  pred open-scoped i:scoped-term, i:list term, o:term.
  open-scoped (scope-body T) [] T.
  open-scoped (scope-arg Body) [Arg | Args] T :- open-scoped (Body Arg) Args T.

  pred read-input i:(pred i:term, o:A), i:(pred o:list (pair term A)), i:term, o:dependency A.
  read-input Lookup _ T (leaf K) :- Lookup T K, !.
  read-input Lookup Env T (projection-input C Args) :-
    projection-app T C Terms, !, std.map Terms (read-input Lookup Env) Args.
  read-input _ Environment T (host-input Expr Args) :-
    Environment Env, scope-term Env T Expr Args.

  pred layout-environment i:list (pair term id), o:list (pair term id).
  layout-environment Inputs Env :-
    std.findall (ordinary-binding _ _) Bindings,
    std.map Bindings (b\p\ sigma n x\ b = ordinary-binding n x, p = pr x {parameter-key n}) Ambient,
    std.append Inputs Ambient Env.

  pred read-layout i:term, i:int, i:list (pair term id), i:list component,
      o:list id, o:list component.
  read-layout (prod Name _ Body) N Inputs Cs [Label | Params] Out :-
    N > 0, !, coq.name->id Name Label, Next is N - 1,
    parameter-key Label Key,
    pi x\ read-layout (Body x) Next [pr x Key | Inputs] Cs Params Out.
  read-layout Ty 0 Inputs Cs [] Out :- read-slots (c\_\s\ s = c) Ty Inputs Cs Out.

  pred read-slots i:(pred i:component, i:term, o:A), i:term, i:list (pair term id),
      i:list component, o:list A.
  read-slots _ _ _ [] [].
  read-slots Keep (prod _ Ty Body) Inputs [slot Key Kind _ | Cs] [S | Rest] :-
    coq.safe-dest-app Ty Head Terms,
    std.map Terms (read-input (input-label Inputs) (layout-environment Inputs)) Args,
    Keep (slot Key Kind Args) Head S,
    pi x\ read-slots Keep (Body x) [pr x Key | Inputs] Cs Rest.

  pred current-layout i:inductive, i:int, i:list component, o:list id, o:list component.
  current-layout I Fixed Cs Params Layout :-
    coq.env.indt I tt N _ _ [K] _,
    Extra is N - Fixed,
    coq.env.typeof (indc K) Ty,
    read-layout Ty Extra [] Cs Params Layout.

  pred export-field-lines i:inductive, i:list component, o:list string.
  export-field-lines I Cs Lines :-
    coq.env.projections I Ps,
    std.map2 Cs Ps (c\p\line\ sigma ref proj db mode\
      if (c = slot _ (mixin-kind ref) _, p = some proj,
          coq.TC.db-for ref db, std.mem db (tc-instance (const proj) _))
        (mode = " [instance]")
        (if (c = slot _ (native-kind _) _) (mode = " [Coercion]") (mode = " [explicit]")),
      slot-line [] mode c line) Lines.

  pred section-lines i:string, i:list string, o:list string.
  section-lines _ [] [].
  section-lines Title [Line | Lines] [Title, Line | Lines].

  pred combination-lines i:gref, o:list string.
  combination-lines Ref Lines :-
    mixin-combination Ref (some Base) Fixed Remaining _ _, !,
    coq.gref->id (indt Base) BaseName,
    BaseLine is "Packed base: " ^ BaseName,
    std.map Fixed (slot-line [] " [fixed]") FixedLines,
    section-lines "Additional fixed components:" FixedLines Additional,
    Ref = indt Export, export-field-lines Export Remaining Fields,
    std.append [BaseLine | Additional] ["Remaining components:" | Fields] Lines.
  combination-lines Ref Lines :-
    mixin-combination Ref _ Fixed Parts _ _, !,
    std.map Fixed component-key Keys,
    FixedLine is "Fixed keys: [" ^ {std.string.concat ", " Keys} ^ "]",
    Ref = indt I, std.length Fixed F,
    current-layout I F {std.append Fixed Parts} _ Layout,
    std.drop F Layout Remaining, export-field-lines I Remaining Fields,
    Lines = [FixedLine, "Expanded components:" | Fields].
  combination-lines _ [].

  % Account for each metadata row exactly once, in physical field order.
  pred align-field-names i:inductive, i:list component, i:list field-name-info,
      o:list (field-info component).
  align-field-names _ [] [] [] :- !.
  align-field-names I [] Extra _ :- coq.error "Unexpected field metadata in" I Extra.
  align-field-names I [C | Cs] Rows [named-field C History Origins | Ordered] :-
    component-key C Key,
    std.partition Rows (r\ r = named-field Key _ _) Matches Rest,
    if (Matches = [named-field _ History Origins]) true
      (coq.error "Expected exactly one field metadata entry in" I "for key" Key),
    align-field-names I Cs Rest Ordered.

  pred field-spelling i:field-info component, o:field-name-info.
  field-spelling (named-field C H Origins) (named-field {component-key C} H Origins).

  pred struct-ancestors i:list struct-parent, o:list inductive.
  struct-ancestors Ps Is :-
    std.map-filter Ps (p\i\ p = named-parent i _, struct-spec i _ _) Is.

  pred spec i:inductive, o:list inductive, o:list component.
  spec I Parents Cs :- struct-spec I Ps Cs, struct-ancestors Ps Parents.

  pred ancestors i:list inductive, i:list inductive, o:list inductive.
  ancestors [] Seen Seen.
  ancestors [P | Parents] Seen All :-
    if (std.mem Seen P) (ancestors Parents Seen All) (
      spec P More _,
      ancestors More [P | Seen] Next,
      ancestors Parents Next All).

  pred contains-key i:id, i:list component.
  contains-key Key Cs :- std.mem Cs (slot Key _ _).

  pred merge i:list component, i:list component, o:list component.
  merge [] Cs Cs.
  merge [C | Rest] Cs Out :-
    component-key C Key,
    if (contains-key Key Cs)
      (if (C = slot Key Kind Inputs, available-component Cs Key Kind Inputs) (Next = Cs)
         (coq.error "Incompatible definitions of component" Key))
      (std.append Cs [C] Next),
    merge Rest Next Out.

  pred close i:inductive, o:list component.
  close I Cs :- parent-components I Cs, !.
  close I Cs :- struct-spec I _ Cs.

  % During one declaration these entries specialize previously discharged parents.
  kind instantiated-slot type.
  type parent-slot component -> term -> gref -> instantiated-slot.
  pred parent-instance i:inductive, o:term, o:list instantiated-slot.
  pred parent-inputs i:inductive, o:list term.
  parent-inputs I Args :- parent-instance I Ty _, coq.safe-dest-app Ty _ Args.
  pred parent-components i:inductive, o:list component.
  parent-components I Layout :- parent-instance I _ Slots, std.map Slots (s\c\ s = parent-slot c _ _) Layout.

  pred shared-key i:id, i:list (list component).
  shared-key Key [Branch | Branches] :-
    if (contains-key Key Branch)
      (std.exists Branches (contains-key Key))
      (shared-key Key Branches).

  pred parent-layout i:struct-parent, o:list component.
  parent-layout (named-parent I _) Cs :- close I Cs.
  pred close-parents i:list (list component), o:list component.
  close-parents Branches Cs :-
    std.fold Branches [] merge Ordered,
    std.partition Ordered (c\ shared-key {component-key c} Branches) Shared Rest,
    std.append Shared Rest Cs.

  % Keep the first key for each class head in the complete packed order.
  pred auto-instance i:list component, i:component.
  auto-instance Cs (slot Key (mixin-kind Ref) _) :-
    coq.TC.class? Ref,
    std.filter Cs (c\ c = slot _ (mixin-kind Ref) _) [slot Key _ _ | _].

  pred component-key i:component, o:id.
  component-key (slot K _ _) K.

  pred inspection-names o:list field-name-info.

  pred parent-sources i:list inductive, i:id, o:list id.
  parent-sources [] _ [].
  parent-sources [P | Ps] Key Sources :-
    parent-sources Ps Key Rest,
    if (inspection-names Names, std.mem Names (named-field Key _ Origins),
        std.mem Origins (inherited-field P _))
      (coq.gref->id (indt P) Name, Sources = [Name | Rest])
      (Sources = Rest).

  pred slot-line i:list inductive, i:string, i:component, o:string.
  slot-line Parents Mode (slot Key (mixin-kind Ref) Deps) Line :-
    coq.gref->id Ref Mixin,
    parent-sources Parents Key Sources,
    std.map Deps input-text Labels,
    DepText is "[" ^ {std.string.concat ", " Labels} ^ "]",
    if (Sources = []) (Suffix = " (declared here)")
      (Suffix is " (from " ^ {std.string.concat ", " Sources} ^ ")"),
    Line is "  " ^ Key ^ " : " ^ Mixin ^ " " ^ DepText ^ Suffix ^ Mode.

  slot-line _ Mode (slot Key (native-kind Head) Args) Line :-
    std.map Args input-text Labels, parent-label (native-parent Head Labels) Label,
    Line is "  " ^ Key ^ " : " ^ Label ^ Mode.

  pred registration-label i:view-registration, o:string.
  registration-label explicit-view "explicit".
  registration-label coercion-view "Coercion".
  registration-label canonical-view "Canonical".
  registration-label coercion-canonical-view "Coercion, Canonical".

  pred view-line i:struct-conversion, o:string.
  view-line (conversion _ _ Ref Registration) Line :-
    coq.gref->id (const Ref) Name,
    registration-label Registration Label,
    Line is "  " ^ Name ^ " [" ^ Label ^ "]".

  pred packer-line i:constant, o:string.
  packer-line Ref Line :-
    coq.gref->id (const Ref) Name,
    Line is "  " ^ Name.

  pred export-line i:(pair inductive (list id)), o:string.
  export-line (pr Export Keys) Line :-
    coq.gref->id (indt Export) Name,
    Line is "  " ^ Name ^ " [" ^ {std.string.concat ", " Keys} ^ "]".

  pred parent-label i:struct-parent, o:id.
  parent-label (native-parent sort-head []) "Type".
  parent-label (native-parent (ref-head Ref) Args) Label :-
    coq.gref->id Ref Head, std.string.concat " " [Head | Args] Label.
  parent-label (named-parent I Args) Label :-
    coq.gref->id (indt I) Head, std.string.concat " " [Head | Args] Label.

  pred print-struct i:list struct-parent, i:id, i:list id, i:list inductive, i:list component,
      i:list struct-conversion, i:list constant, i:list (pair inductive (list id)).
  print-struct Declared Name Params Parents Cs Views Packers Exports :-
    std.map Declared parent-label Names,
    Title is "Minks structure " ^ Name,
    if (Params = []) (Header = [Title])
      (ParamLine is "Parameters: [" ^ {std.string.concat ", " Params} ^ "]",
       Header = [Title, ParamLine]),
    if (Names = []) (ParentLine = "Direct parents: none")
      (ParentLine is "Direct parents: " ^ {std.string.concat ", " Names}),
    std.map Cs (c\lines\ sigma mode line history\
      if (c = slot _ (native-kind _) _) (mode = " [Coercion]")
        (if (auto-instance Cs c) (mode = " [instance]") (mode = " [explicit]")),
      slot-line Parents mode c line,
      if (inspection-names Ns, std.mem Ns (named-field {component-key c} history _),
          history = [_ | _])
        (sigma retired\ retired is "    Retired keys: [" ^ {std.string.concat ", " history} ^ "]",
         lines = [line, retired]) (lines = [line])) FieldRows,
    section-lines "Conversions:" {std.map Views view-line} Conversions,
    section-lines "Packing functions:" {std.map Packers packer-line} Packing,
    section-lines "Relative interfaces:" {std.map Exports export-line} Interfaces,
    std.flatten [Header, [ParentLine, "Packed fields:"], {std.flatten FieldRows},
                 Conversions, Packing, Interfaces] Lines,
    coq.say {std.string.concat "\n" Lines}.
}}.
