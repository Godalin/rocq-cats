From elpi Require Import elpi.
From Minks Require Import Spec.
From Minks Require Search.

(** * Flat structure generator

    The generator declares a flat record from a checked context and builds
    the maps between records by assembling constructors from the
    components that supply their fields. *)

Elpi File minks.flat lp:{{
  pred field-name i:id, i:id, o:id.
  field-name N Key F :- F is N ^ "_" ^ Key.

  % Secondary bases keep key names even when they have the same type.
  pred projection-id i:id, i:list comp, i:comp, o:id.
  projection-id N Cs C F :-
    C = comp _ _ _ none _ Ty, primary-base Cs C,
    head-ref Ty Ref, !, coq.gref->id Ref Name, F is N ^ "To" ^ Name.
  projection-id N _ C F :- comp-key C K, field-name N K F.

  % Declarations generated together share the universe prefix of their header.
  pred header-universes o:list univ.variable.
  header-universes [].

  pred header-global i:gref, o:term.
  header-global Ref Head :-
    header-universes Levels, coq.env.global Ref Fresh,
    if (Levels = []) (Head = Fresh) (
      Fresh = pglobal _ Original, coq.univ-instance Original Vars,
      std.length Levels N, std.drop N Vars Tail,
      coq.univ-instance Instance {std.append Levels Tail},
      @uinstance! Instance => coq.env.global Ref Head).

  % The record being declared, and the instances of its parents and ancestors.
  pred active-family o:inductive, o:list term.
  pred parent-instance i:inductive, o:term.
  pred parent-inputs i:inductive, o:list term.
  parent-inputs I Args :- parent-instance I Ty, coq.safe-dest-app Ty _ Args.

  pred family-args i:inductive, o:list term.
  family-args I Args :- active-family I Args, !.
  family-args I Args :- parent-inputs I Args, !.

  % A reference of record I applied to the arguments in use.
  pred family-global i:inductive, i:gref, o:term.
  family-global I Ref T :-
    if (active-family I _) (header-global Ref Head) (coq.env.global Ref Head),
    family-args I Args, coq.mk-app Head Args T.

  pred constructor i:inductive, o:term.
  constructor I Ctor :- coq.env.indt I tt _ _ _ [K] _, family-global I (indc K) Ctor.

  pred apply-fields i:list term, i:term, o:list term.
  apply-fields [] _ [].
  apply-fields [F | Fs] X [T | Ts] :-
    % Canonical lookup distinguishes a primitive projection from its
    % compatibility constant. The projected record already carries its header.
    if (coq.safe-dest-app F Head _, coq.env.global (const C) Head,
        coq.env.primitive-projection? P C Index)
      (T = app [primitive (proj P Index), X])
      (T = app [F, X]),
    apply-fields Fs X Ts.

  % The stored fields of a value X : I Args.
  pred field-values i:inductive, i:term, o:list term.
  field-values I X Vs :-
    minks.stored-projections I Ps, std.map Ps (family-global I) Fs, apply-fields Fs X Vs.

  % Bind the variables that supply the fields of record I to the fields of X.
  pred field-env i:inductive, i:list comp, i:term, o:list (pair term term).
  field-env I Cs X Env :-
    map-into I Cs Xs, field-values I X Vs, std.map2 Xs Vs (x\v\p\ p = pr x v) Env.

  % The record being declared stores its components in context order.
  pred self-env i:inductive, i:list comp, i:term, o:list (pair term term).
  self-env I Cs X Env :-
    field-values I X Vs, std.map2 Cs Vs (c\v\p\ sigma x\ comp-var c x, p = pr x v) Env.

  pred assemble-vars i:term, i:list term, i:list (pair term term), o:term.
  assemble-vars Ctor Xs Env T :- std.map Xs (subst Env) Args, coq.mk-app Ctor Args T.

  % The constructor of record I, applied to the components that supply its fields.
  pred assemble i:inductive, i:list comp, i:list (pair term term), o:term.
  assemble I Cs Env T :- constructor I Ctor, map-into I Cs Xs, assemble-vars Ctor Xs Env T.

  % Abstract the components that Env does not supply, then build the body.
  pred pack-missing i:list comp, i:list (pair term term),
      i:(list (pair term term) -> term -> prop), o:term.
  pack-missing [] Env Build T :- Build Env T.
  pack-missing [C | Cs] Env Build T :-
    comp-var C X,
    if (std.mem Env (pr X _)) (pack-missing Cs Env Build T) (
      comp-key C K, coq.id->name K N, subst Env {comp-type C} Ty,
      T = fun N Ty Body, pi y\ pack-missing Cs [pr X y | Env] Build (Body y)).

  pred view-name i:id, i:inductive, o:id.
  view-name Child Ancestor Name :-
    coq.gref->id (indt Ancestor) AncestorName,
    Name is Child ^ "To" ^ AncestorName.

  pred declare-view i:id, i:term, i:inductive, i:(term -> term), o:constant.
  declare-view Child ChildTy Ancestor Body View :-
    view-name Child Ancestor Name,
    declare-map Name (fun `child` ChildTy Body) View.

  % A parent with a different primary base would give an implicit path
  % to a secondary value, even if the two values have the same type.
  pred preserves-base i:list comp, i:list comp.
  preserves-base Cs Ps :-
    if (primary-base Ps (comp Keys _ _ _ _ _))
      (primary-base Cs (comp Child _ _ _ _ _), meets Keys Child)
      true.

  % Canonical inference must preserve the child's explicit mixin choices.
  pred parent-mode i:list comp, i:list inductive, i:inductive, i:list comp, o:view-registration.
  parent-mode Cs Parents P Ps Mode :-
    if (preserves-base Cs Ps)
      (if (Ps = [_ | _], std.forall Ps (p\
        if (auto-instance Ps p) (sigma class c\ p = comp class _ _ _ _ _,
          class-comp Cs class c, auto-instance Cs c) true))
        (if (std.mem Parents P) (Mode = coercion-canonical-view) (Mode = canonical-view))
        (if (std.mem Parents P) (Mode = coercion-view) (Mode = explicit-view)))
      (Mode = explicit-view).

  pred ancestor-view i:inductive, i:term, i:list comp, i:list inductive, i:inductive,
      o:struct-conversion.
  ancestor-view I ChildTy Cs Parents P (conversion I P View Mode) :-
    coq.gref->id (indt I) Child,
    (pi x\ sigma env\ self-env I Cs x env, assemble P Cs env (Body x)),
    declare-view Child ChildTy P Body View,
    parent-instance P Ty,
    open-fields P Ty (ps\ parent-mode Cs Parents P ps Mode).

  pred register-parent-view i:struct-conversion.
  register-parent-view (conversion _ _ View Mode) :-
    if (std.mem [coercion-view, coercion-canonical-view] Mode)
      (@global! => coq.coercion.declare (coercion (const View) _ _ _))
      true,
    if (std.mem [canonical-view, coercion-canonical-view] Mode)
      (coq.CS.declare-instance (const View))
      true.

  % Pack the child from a direct parent and the components it lacks.
  pred pack-from-parent i:id, i:inductive, i:list comp, i:inductive, o:constant.
  pack-from-parent Child I Cs P Pack :-
    coq.gref->id (indt P) PName, Name is Child ^ "Of" ^ PName,
    family-global P (indt P) PTy, constructor I Ctor,
    std.map Cs comp-var Xs,
    (pi p\ sigma env\ field-env P Cs p env,
      pack-missing Cs env (e\t\ assemble-vars Ctor Xs e t) (Body p)),
    declare-map Name (fun `parent` PTy Body) Pack.

  pred register-packed-projection i:constant, i:gref.
  register-packed-projection C Target :-
    minks.projection-hint (const C) Target,
    coq.TC.declare-instance (const C) 4.

  pred register-base i:constant.
  register-base P :-
    @global! => @reversible! => coq.coercion.declare (coercion (const P) _ _ _).

  % Mixin fields are instances when they are the default of their class;
  % the first base is a coercion.
  pred register-field i:(pred i:constant, i:gref), i:list comp, i:pair comp constant.
  register-field Register Cs (pr C P) :-
    if (C = comp _ _ _ (some Ref) _ _)
      (if (auto-instance Cs C) (Register P Ref) true)
      (if (primary-base Cs C) (register-base P) true).

  % ---------------------------------------------------------------------
  % Views inferred from fields.

  % Align the stored fields of Target with components of Cs by identity and
  % infer Target's indices by matching their types. Indices must be
  % ordinary parameters in Params or section variables.
  pred match-layout i:inductive, i:list term, i:list comp, o:list term, o:list int.
  match-layout Target Params Cs Indices Positions :-
    field-classes Target Rows,
    std.map Rows (r\i\ sigma class\ field-class r class, comp-position Cs class 0 i) Positions,
    std.map Positions (i\c\ std.nth i Cs c) Aligned,
    coq.env.indt Target tt N _ _ [K] _, coq.env.typeof (indc K) Raw,
    field-pattern Raw CtorTy,
    std.map {std.iota N} (_\u\ true) Indices,
    coq.subst-prod Indices CtorTy Fields,
    match-fields Fields Aligned,
    coq.env.section-variables Section,
    std.forall Indices (u\ not (var u),
      (std.mem Params u ; u = global (const V), std.mem Section V)).

  pred comp-position i:list comp, i:list identity, i:int, o:int.
  comp-position [comp K _ _ _ _ _ | Cs] Class N I :-
    if (meets Class K) (I = N) (M is N + 1, comp-position Cs Class M I).

  % Compare argument positions independently of universe instances and
  % sorts. Native heads are compared by their arguments, as for aliases.
  pred field-pattern i:term, o:term.
  field-pattern T P :-
    (pi ref u\ copy (pglobal ref u) (global ref) :- !) =>
    (pi s\ copy (sort s) (sort prop) :- !) => copy T P.

  % A target mixin field needs a source field of that mixin; a native
  % target field accepts any native source field with the same arguments.
  pred match-fields i:term, i:list comp.
  match-fields _ [].
  match-fields (prod _ Ty Body) [comp _ _ _ Head X S | Cs] :-
    mixin-head Ty Head, field-pattern S P,
    argument-pattern Head Ty Q, argument-pattern Head P Q,
    match-fields (Body X) Cs.

  pred argument-pattern i:option gref, i:term, o:term.
  argument-pattern (some _) T T :- !.
  argument-pattern none T P :-
    if (coq.safe-dest-app T _ Args, Args = [_ | _]) (P = app [sort prop | Args]) (P = sort prop).

  pred inferred-body i:term, i:term, i:list term, i:inductive, i:inductive, o:term.
  inferred-body (prod Name Ty Body) Head Params Source Target (fun Name Ty Rest) :- !,
    @pi-decl Name Ty x\ inferred-body (Body x) Head [x | Params] Source Target (Rest x).
  inferred-body _ Head Rev Source Target (fun `child` ChildTy Body) :-
    std.rev Rev Params, coq.mk-app Head Params ChildTy,
    open-fields Source ChildTy (cs\ match-layout Target Params cs Indices Positions),
    coq.env.indt Target tt _ _ _ [K] _, coq.env.global (indc K) Make,
    coq.mk-app Make Indices Ctor,
    minks.stored-projections Source Ps,
    std.map Ps (p\f\ sigma h\ coq.env.global p h, coq.mk-app h Params f) Fs,
    pi x\ sigma values args\ apply-fields Fs x values,
      std.map Positions (i\v\ std.nth i values v) args, coq.mk-app Ctor args (Body x).

  pred inferred-view i:inductive, i:inductive, o:constant.
  inferred-view Source Target View :-
    field-classes Target Small, field-classes Source Large,
    std.length Small N, std.length Large M, N < M,
    not (struct-view Source Target _ _),
    coq.gref->id (indt Source) From, view-name From Target Name,
    coq.env.fresh-global-id Name Name,
    coq.env.current-path Here, std.append Here [Name] Path,
    std.string.concat "." Path Qualified, coq.locate-all Qualified [],
    coq.env.global (indt Source) Head, coq.typecheck Head Arity ok,
    inferred-body Arity Head [] Source Target Term,
    coq.typecheck Term Ty ok,
    @univpoly! => coq.env.add-const Name Term Ty @transparent! View.

  pred find-views i:inductive, i:list struct-conversion, o:list struct-conversion.
  find-views I Declared Views :-
    coq.env.current-path Here,
    std.findall (flat-structure Here _) Previous,
    std.map-filter Previous (row\v\ sigma old view\ row = flat-structure Here old,
        inferred-view old I view, v = conversion old I view explicit-view) Incoming,
    std.map-filter Previous (row\v\ sigma old view\ row = flat-structure Here old,
        not (std.mem Declared (conversion I old _ _)),
        inferred-view I old view, v = conversion I old view explicit-view) Outgoing,
    std.append Outgoing Incoming Views.

  % ---------------------------------------------------------------------
  % Records and maps.

  pred packed-sort i:sort, i:sort, o:sort.
  packed-sort (typ U) (typ V) (typ R) :- !, coq.univ.alg-max U V R.
  packed-sort _ (typ V) (typ V) :- !.
  packed-sort (typ U) _ (typ U) :- !.
  packed-sort _ _ prop.

  % Read the unified instance without unfolding a transparent native head.
  pred head-levels i:term, o:list univ.variable.
  head-levels Ty Levels :-
    coq.safe-dest-app Ty Head _, Head = pglobal _ _, !,
    (@redflags! coq.redflags.nored => coq.reduction.lazy.whd Head (pglobal _ Instance)),
    coq.univ-instance Instance Inherited,
    std.filter Inherited
      (l\ sigma u\ coq.univ.variable u l, not (coq.univ.global? u)) Local,
    std.fold Local [] (l\seen\out\ if (std.mem seen l) (out = seen)
      (out = [l | seen])) Reversed,
    std.rev Reversed Levels.
  head-levels _ [].

  % Abstract the native head's own telescope, independently of the first use.
  pred unused-binder i:id, i:list id, o:id.
  unused-binder Name Used Key :-
    if (std.mem Used Name)
      (Next is Name ^ "'", unused-binder Next Used Key) (Key = Name).

  pred base-record i:id, i:term, i:term, i:list id, o:indt-decl.
  base-record N T (prod Binder Ty Rest) Rev (parameter Key explicit Ty Tail) :- !,
    coq.name->id Binder Hint,
    if (Hint = "_") (Stem = "arg") (Stem = Hint), unused-binder Stem Rev Key,
    pi x\ @pi-parameter Key Ty x\ sigma app\
      coq.mk-app T [x] app,
      base-record N app (Rest x) [Key | Rev] (Tail x).
  base-record N T (sort _) _ (record N (sort S) Ctor Body) :- !,
    std.assert-ok! (coq.typecheck-ty T S) "Expected a native type",
    C = comp [] "carrier" [] none T T, projection-id N [C] C Projection,
    Ctor is "Make" ^ N, Body = field [] Projection T (_\ end-record).
  base-record N T Arity Rev Decl :-
    coq.reduction.lazy.whd Arity Telescope,
    (Telescope = prod _ _ _ ; Telescope = sort _),
    base-record N T Telescope Rev Decl.

  pred add-generated-record i:indt-decl, o:inductive.
  add-generated-record Decl I :-
    (@primitive! => coq.env.add-indt Decl I), minks.glob-record-constructor I.

  pred native-type i:native-head, o:term.
  native-type sort-head (sort (typ U)) :- coq.univ.new U.
  native-type (ref-head Ref) T :- coq.env.global Ref T.

  pred generate-base i:native-head, o:inductive.
  generate-base Head I :- @keep-alg-univs! ==>
    parent-label (native-parent Head []) Label, Name is Label ^ "Carrier",
    native-type Head T,
    std.assert-ok! (coq.typecheck T Arity) "Ill-typed native parent",
    base-record Name T Arity [] Decl,
    std.assert-ok! (coq.typecheck-indt-decl Decl) ("Ill-typed native base " ^ Name),
    head-levels T Levels, (@udecl! Levels tt [] tt => add-generated-record Decl I),
    if (Head = ref-head Ref, coq.arguments.implicit Ref Imps, Imps = [_ | _])
      (@global! => coq.arguments.set-implicit (indt I) Imps) true,
    coq.env.projections I [some P], register-base P.

  pred struct-universes o:upoly-decl.
  pred bind-header i:list header-binder, i:indt-decl, o:indt-decl.
  bind-header [] Decl Bound :- copy-indt-decl Decl Bound.
  bind-header [binder Name Kind Ty Var | H] Decl (parameter Name Kind Domain Tail) :-
    copy Ty Domain, pi x\ (copy Var x :- !) => bind-header H Decl (Tail x).

  pred abstract-term i:list header-binder, i:term, o:term.
  abstract-term [] T Closed :- copy T Closed.
  abstract-term [binder Name _ Ty Var | H] T (fun N Domain Tail) :-
    coq.id->name Name N, copy Ty Domain,
    pi x\ (copy Var x :- !) => abstract-term H T (Tail x).

  pred merge-levels i:list univ.variable, i:list univ.variable, o:list univ.variable.
  merge-levels First Rest Levels :-
    std.filter Rest (l\ not (std.mem First l)) New, std.append First New Levels.

  % Name the products of a map's type after the binders of its body. Rocq
  % renames binders that clash with the context of the declaring command.
  pred name-products i:term, i:term, o:term.
  name-products (fun N _ B) (prod _ Ty Bo) (prod N Ty Out) :- !,
    pi x\ name-products (B x) (Bo x) (Out x).
  name-products _ T T.

  pred header-args i:list header-binder, o:list term.
  header-args H Args :- std.map H (b\x\ b = binder _ _ _ x) Args.

  pred header-kinds i:list header-binder, o:list implicit_kind.
  header-kinds H Ks :- std.map H (b\k\ b = binder _ k _ _) Ks.

  pred set-binder-kinds i:list implicit_kind, i:gref.
  set-binder-kinds Ks Ref :- @global! => coq.arguments.set-implicit Ref [Ks].

  pred declare-map i:id, i:term, o:constant.
  declare-map Name Term Ref :-
    local-header H, abstract-term H Term Closed,
    std.assert-ok! (coq.typecheck Closed Ty) ("Ill-typed map " ^ Name),
    name-products Closed Ty NamedTy, header-universes Levels,
    (@udecl! Levels tt [] tt => coq.env.add-const Name Closed NamedTy @transparent! Ref),
    if (H = []) true (set-binder-kinds {header-kinds H} (const Ref)).

  % Anonymous definitions retain the declared parent applications at discharge.
  pred parent-fields i:list inductive, i:list comp, o:term.
  parent-fields [] _ {{ Prop }}.
  parent-fields [P | Ps] Cs (let `_` Ty Value _\ Tail) :-
    parent-instance P Ty, coq.safe-dest-app Ty Head Args,
    coq.env.indt P tt _ _ _ [K] _,
    if (Head = pglobal _ U) (@uinstance! U => coq.env.global (indc K) Ctor)
      (coq.env.global (indc K) Ctor),
    map-into P Cs Xs, coq.mk-app Ctor Args Make, coq.mk-app Make Xs Value,
    parent-fields Ps Cs Tail.

  % A field is named by its written projection alias, otherwise by its key.
  pred packed-name i:id, i:list comp, i:list (pair term id), i:comp, o:name.
  packed-name N Cs Projections C Name :-
    comp-var C X,
    if (std.mem Projections (pr X F)) true (projection-id N Cs C F), coq.id->name F Name.

  pred declare-packed i:id, i:list inductive, i:list comp, i:list (pair term id),
      o:inductive, o:list term.
  declare-packed N Parents Cs Projections I Args :- @keep-alg-univs! ==>
    local-header H, header-args H Args,
    parent-fields Parents Cs Tail,
    close-comps Cs (packed-name N Cs Projections) Tail Telescope,
    abstract-term H Telescope Bound,
    minks.add-record N Bound I,
    if (H = []) true (
      header-kinds H Kinds, coq.env.indt I tt _ _ _ [Ctor] _,
      set-binder-kinds Kinds (indc Ctor),
      minks.stored-projections I Stored,
      std.forall Stored (set-binder-kinds Kinds)).

  pred generate-views i:id, i:list inductive, i:list inductive, i:list comp, i:inductive,
      o:list struct-conversion, o:list constant.
  generate-views N Parents Ancestors Cs I Views Packers :-
    family-global I (indt I) ChildTy,
    minks.stored-projections I Ps,
    std.map2 Cs Ps (c\p\r\ sigma c'\ p = const c', r = pr c c') Fields,
    std.forall Fields (register-field register-packed-projection Cs),
    std.map Ancestors
      (p\v\ std.assert! (ancestor-view I ChildTy Cs Parents p v)
        "Could not generate an ancestor view") ParentViews,
    std.map-filter Fields (f\v\ sigma ty head base proj c\
      f = pr c proj, c = comp _ _ _ none _ ty, primary-base Cs c,
      coq.safe-dest-app ty head _, coq.env.global (indt base) head,
      v = conversion I base proj coercion-view) BaseViews,
    std.append ParentViews BaseViews Declared,
    find-views I Declared OtherViews,
    coq.env.current-path Here,
    record-fact (flat-structure Here I),
    std.append Declared OtherViews Views,
    std.forall ParentViews register-parent-view,
    std.filter Ancestors (p\ std.mem Parents p) DirectParents,
    std.map DirectParents (p\f\ pack-from-parent N I Cs p f) Packers.
}}.
