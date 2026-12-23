From elpi Require Import elpi.
From Minks Require Import
  Spec
  Component
  Flat
  Resolve.

(** * Relative interfaces

    Fix a dependency-closed selection of components as parameters.
    The remaining components become fields of a generated class.
    The class supports ordinary instance search. Its virtual mixin
    expansion refers back to the selected components of the original
    structure, so a later declaration can share them by key. *)

Elpi File minks.relative lp:{{
  pred distinct-selection i:list id.
  distinct-selection [].
  distinct-selection [Key | Keys] :-
    if (std.mem Keys Key)
      (coq.error "Repeated export selection:" Key) true,
    distinct-selection Keys.

  % Component keys and at most one packed base.
  pred export-selection i:list comp, i:list id, o:option inductive, o:list comp.
  export-selection Cs Selection Base Selected :-
    distinct-selection Selection,
    std.partition Selection (k\ keyed Cs k _) Keys Packed,
    std.map Keys (keyed Cs) Selected,
    if (Packed = []) (Base = none) (
      if (Packed = [Name]) true
        (coq.error "Expected at most one packed export base:" Packed),
      if (coq.locate-all Name [_ | _], coq.locate Name Ref, packed-ref Ref I) true
        (coq.error "Unknown export parameter key or packed structure:" Name),
      Base = some I).

  % A declared ancestor already has its instance. For an independent base,
  % use the same identity alignment and index inference as structural views.
  pred with-export-base i:list comp, i:option inductive, i:(list term -> prop).
  with-export-base _ none K :- K [].
  with-export-base Cs (some Base) K :- parent-inputs Base _, !, map-into Base Cs Xs, K Xs.
  with-export-base Cs (some Base) K :-
    local-header H, header-args H Params,
    if (match-layout Base Params Cs Inputs Positions) true
      (coq.error "Export base is not a substructure:" Base),
    std.map Positions (i\x\ sigma c\ std.nth i Cs c, comp-var c x) Xs,
    coq.env.global (indt Base) Head, coq.mk-app Head Inputs Ty,
    parent-instance Base Ty => K Xs.

  % Visit fields backwards so every newly found dependency is still
  % ahead in the scan. Partition in layout order and omit components
  % already supplied by the packed base from the individual parameters.
  pred relative-layout i:list comp, i:list term, i:list comp, o:list comp, o:list comp.
  relative-layout Cs Covered Selected Fixed Remaining :-
    std.map Selected comp-var Roots, std.append Roots Covered Seeds,
    std.fold {std.rev Cs} Seeds (c\seen\out\ sigma x deps\ comp-var c x,
      if (std.mem seen x) (comp-deps Cs {comp-type c} deps, std.append deps seen out)
        (out = seen)) Closure,
    std.partition Cs (c\ sigma x\ comp-var c x, std.mem Closure x) AllFixed Remaining,
    std.filter AllFixed (c\ sigma x\ comp-var c x, not (std.mem Covered x)) Fixed.

  % Substitute fixed values and earlier residual fields into each field
  % type. Accumulate the class sort while checking these types.
  pred relative-fields i:list (pair comp id), i:list (pair term term), i:sort, o:sort, o:record-decl.
  relative-fields [] _ Sort Sort end-record.
  relative-fields [pr C F | Cs] Env Current Sort (field [] F Ty Tail) :-
    comp-var C X, subst Env {comp-type C} Ty,
    std.assert-ok! (coq.typecheck-ty Ty FieldSort) ("Ill-typed field " ^ F),
    packed-sort Current FieldSort Next, coq.id->name F Name,
    pi x\ @pi-decl Name Ty x\ relative-fields Cs [pr X x | Env] Next Sort (Tail x).

  % Bind individual fixed components before exposing the residual fields
  % in their original dependency order.
  pred relative-record i:id, i:list comp, i:list (pair comp id), i:list (pair term term), o:indt-decl.
  relative-record Name [] Remaining Env (record Name (sort Sort) Ctor Body) :-
    Ctor is "Make" ^ Name,
    relative-fields Remaining Env prop Sort Body.
  relative-record Name [C | Fixed] Remaining Env (parameter Key explicit Ty Tail) :-
    comp-key C Key, comp-var C X, subst Env {comp-type C} Ty,
    pi x\ @pi-parameter Key Ty x\
      relative-record Name Fixed Remaining [pr X x | Env] (Tail x).

  % Pair source variables covered by the base with projections of the
  % supplied value, in base constructor order.
  pred base-env i:inductive, i:list term, i:term, o:list (pair term term).
  base-env Base Covered X Env :-
    field-values Base X Vs, std.map2 Covered Vs (x\v\p\ p = pr x v) Env.

  % Bind the packed base first when present. Its projections replace
  % covered variables in both fixed parameters and residual fields.
  pred relative-declaration i:id, i:option inductive, i:list term, i:list comp,
      i:list (pair comp id), o:indt-decl.
  relative-declaration Name none _ Fixed Remaining Decl :-
    relative-record Name Fixed Remaining [] Decl.
  relative-declaration Name (some Base) Covered Fixed Remaining
      (parameter "base" explicit Ty Tail) :-
    family-global Base (indt Base) Ty,
    pi x\ @pi-parameter "base" Ty x\
      relative-record Name Fixed Remaining {base-env Base Covered x} (Tail x).

  pred binder-levels i:indt-decl, o:list univ.variable.
  binder-levels (parameter _ _ Ty _) Levels :- !, head-levels Ty Levels.
  binder-levels _ [].

  % A relative class retains the header binders used by its signature,
  % including dependencies of the selected binder types.
  pred used-header i:list header-binder, i:indt-decl, o:list header-binder.
  used-header [] _ [].
  used-header [B | H] Decl Out :-
    B = binder _ _ _ X, used-header H Decl Rest,
    if (occurs X Decl ; std.exists Rest (b\ sigma ty\ b = binder _ _ ty _, occurs X ty))
      (Out = [B | Rest]) (Out = Rest).

  % A field that omits a fixed mixin cannot identify that input.
  % Require an available interface instead of searching for the input
  % to construct an interface just to read this field.
  pred relative-inference i:inductive, i:list comp, i:list comp, i:list (pair comp constant).
  relative-inference Export Cs Fixed Fields :-
    std.filter Fixed instance-field Inputs,
    std.partition Fields (f\ sigma c\ f = pr c _, instance-field c,
      std.exists Inputs (b\ not (occurs {comp-var b} {comp-type c}))) Direct Native,
    indexed-fields Export ff Cs Direct,
    register-fields Export (p\_\ coq.TC.declare-instance (const p) 2) Cs Native.

  % Keep only header inputs used by the class. Return their actual
  % arguments for the maps and register the class projections.
  pred declare-relative i:id, i:option inductive, i:list term, i:list comp,
      i:list comp, i:list comp, o:inductive, o:list term.
  declare-relative Name Base Covered Cs Fixed Remaining Export Args :-
    std.map Remaining (c\p\ sigma f\ projection-id Name Cs c f, p = pr c f) Named,
    relative-declaration Name Base Covered Fixed Named Open,
    local-header H, used-header H Open Needed, bind-header Needed Open Decl,
    header-args Needed Args,
    std.assert-ok! (coq.typecheck-indt-decl Decl)
      ("Ill-typed relative interface " ^ Name),
    header-universes Prefix, merge-levels Prefix {binder-levels Open} Levels,
    (@udecl! Levels tt [] tt => add-generated-record Decl Export),
    coq.TC.declare-class (indt Export),
    minks.stored-projections Export Refs,
    std.map Fixed (c\k\ k = maximal) Implicits,
    if (Base = none) (All = Implicits) (All = [maximal | Implicits]),
    std.append {header-kinds Needed} All Kinds,
    std.forall Refs (set-binder-kinds Kinds),
    std.map2 Remaining Refs (c\r\p\ sigma c'\ r = const c', p = pr c c') Fields,
    relative-inference Export Cs Fixed Fields.

  % Pack the child from the base, the fixed components and the interface.
  pred relative-packer i:option inductive, i:list term, i:list comp, i:list comp,
      i:inductive, i:inductive, o:term.
  relative-packer none _ Fixed Cs I Export T :- packer-body [] [] Fixed Cs I Export T.
  relative-packer (some Base) Covered Fixed Cs I Export (fun `base` Ty Body) :-
    family-global Base (indt Base) Ty,
    pi x\ packer-body [x] {base-env Base Covered x} Fixed Cs I Export (Body x).

  % Interleave the residual projections with fixed inputs in source
  % constructor order.
  pred packer-body i:list term, i:list (pair term term), i:list comp, i:list comp,
      i:inductive, i:inductive, o:term.
  packer-body Bases Env Fixed Cs I Export T :-
    pack-missing Fixed Env (env\t\ sigma fixed args class ty body\
      std.map Fixed (c\v\ sigma x\ comp-var c x, subst env x v) fixed,
      std.append Bases fixed args,
      family-global Export (indt Export) class, coq.mk-app class args ty,
      t = fun `view` ty body,
      pi v\ sigma ps vs remaining read all ctor\
        minks.stored-projections Export ps,
        % Read the interface through its projection constants, as written by hand.
        std.map ps (p\f\ sigma h\ family-global Export p h,
          coq.mk-app h {std.append args [v]} f) vs,
        std.filter Cs (c\ sigma x\ comp-var c x, not (std.mem env (pr x _))) remaining,
        std.map2 remaining vs (c\w\p\ sigma x\ comp-var c x, p = pr x w) read,
        std.append env read all,
        constructor I ctor, assemble-vars ctor {std.map Cs comp-var} all (body v)) T.

  pred relative-pack-name i:id, i:id, o:id.
  relative-pack-name Child Name PackName :- PackName is Child ^ "Of" ^ Name.

  % After the fixed inputs, Rocq can insert the view or take it by
  % position. An unindexed export still takes its only witness explicitly.
  pred relative-arguments i:constant, i:list id.
  relative-arguments _ [].
  relative-arguments Pack ([_ | _] as Inputs) :-
    local-header H,
    std.map Inputs (_\k\ k = explicit) Fixed,
    std.append {header-kinds H} Fixed Prefix,
    std.append Prefix [maximal] Inferred,
    std.append Prefix [explicit] Selected,
    @global! => coq.arguments.set-implicit (const Pack) [Inferred, Selected].

  % Rocq 9.3 generalizes both lists at End but keeps their old arity
  % bounds. Reapply the discharged lists to recompute those bounds.
  pred refresh-relative-arguments i:id, i:inductive.
  refresh-relative-arguments Child I :-
    metadata I (packed _ _ _ Exports),
    std.forall Exports (e\ sigma export name pack kinds\
      e = pr export _, coq.gref->id (indt export) name,
      coq.locate {relative-pack-name Child name} pack,
      coq.arguments.implicit pack kinds,
      if (kinds = [_, _ | _]) (@global! => coq.arguments.set-implicit pack kinds) true).

  % Scope the packed base application over the entire export, including
  % both maps.
  pred generate-relative i:id, i:inductive, i:list comp,
      i:list inductive, i:list struct-conversion, i:id, i:list id,
      o:inductive, o:list id.
  generate-relative Child I Cs Ancestors Views Name Selection Export Parameters :-
    export-selection Cs Selection Base Selected,
    with-export-base Cs Base (covered\
      emit-relative Child I Cs Ancestors Views Name Base covered Selected Export Parameters).

  % Reject overlapping inputs and empty residuals before declaration. Use
  % source projections for virtual expansion and class projections for
  % search. Only primary residual fields permit automatic reassembly.
  pred emit-relative i:id, i:inductive, i:list comp, i:list inductive,
      i:list struct-conversion, i:id, i:option inductive, i:list term, i:list comp,
      o:inductive, o:list id.
  emit-relative Child I Cs Ancestors Views Name Base Covered Selected Export Parameters :-
    std.forall Selected (c\ sigma x k\ comp-var c x, comp-key c k,
      if (std.mem Covered x)
        (coq.error "Export key is already supplied by the packed base:" k) true),
    relative-layout Cs Covered Selected Fixed Remaining,
    if (Remaining = []) (coq.error "No components remain to export:" Name) true,
    declare-relative Name Base Covered Cs Fixed Remaining Export Args,
    active-family Export Args => (
      std.map Fixed comp-key FixedKeys,
      std.map Remaining comp-key RemainingKeys,
      % Source projections identify the components of the virtual mixin.
      % Export projections carry the independent hints and search cuts.
      minks.stored-projections I ChildRefs,
      std.map2 Cs ChildRefs (c\r\p\ sigma x c'\ comp-var c x, r = const c', p = pr x c') ByVar,
      std.map Remaining (c\o\ sigma x\ comp-var c x, std.mem ByVar (pr x o)) Origins,
      coq.env.indt Export tt _ _ _ [Ctor] _,
      minks.stored-projections Export Projections,
      if (std.forall Remaining (primary-field Cs))
        (minks.cut-assembly Projections (indc Ctor),
         coq.TC.declare-instance (indc Ctor) 3)
        true,
      if (Base = some B)
        (coq.gref->id (indt B) BaseName, Parameters = [BaseName | FixedKeys])
        (Parameters = FixedKeys),
      std.zip RemainingKeys Origins Supplied,
      record-fact (declared (indt Export) (relative (relative-interface Base FixedKeys Supplied))),
      constructor Export MakeExport,
      family-global I (indt I) ChildTy,
      (pi x\ sigma env bases fields\ self-env I Cs x env,
        relative-source Base Cs Views env x bases,
        std.map {std.append Fixed Remaining} (c\t\ sigma v\ comp-var c v, subst env v t) fields,
        coq.mk-app MakeExport {std.append bases fields} (Read x)),
      declare-view Child ChildTy Export Read Extraction,
      % Every component is available directly on the packed source.
      % Do not search for that source through its own export.
      if (Fixed = [_ | _] ; Base = some Ancestor, std.mem Ancestors Ancestor)
        (register-packed-projection I ff Extraction (indt Export),
         minks.guard-fields [const Extraction])
        true,
      relative-pack-name Child Name PackName,
      relative-packer Base Covered Fixed Cs I Export Packer,
      declare-map PackName Packer Pack,
      relative-arguments Pack Parameters).

  % The packed base of an extraction: a declared view, or the assembled record.
  pred relative-source i:option inductive, i:list comp, i:list struct-conversion,
      i:list (pair term term), i:term, o:list term.
  relative-source none _ _ _ _ [].
  relative-source (some Base) Cs Views Env X [T] :-
    if (std.mem Views (conversion _ Base View))
      (local-header H, header-global (const View) Head,
       coq.mk-app Head {std.append {header-args H} [X]} T)
      (assemble Base Cs Env T).
}}.
