From elpi Require Import elpi.
From Minks Require Import Spec Flat.
From Minks Require Search.

(** * Inference for packed structures

    Select the forward views for Rocq and the reverse projection pairs
    for the fallback hook. Explicit packers exist independently of their
    use during unification. *)

Elpi File minks.resolve lp:{{
  % A parent with a different primary base would give an implicit path
  % to a secondary value, even if the two values have the same type.
  pred preserves-base i:list comp, i:list comp.
  preserves-base Cs Ps :-
    if (primary-base Ps (comp Keys _ _ _ _ _))
      (primary-base Cs (comp Child _ _ _ _ _), meets Keys Child)
      true.

  % A canonical view keeps the first choice of every parent class.
  pred preserves-choices i:list comp, i:list comp.
  preserves-choices Cs Ps :-
    Ps = [_ | _],
    std.filter Ps (primary-field Ps) Choices,
    std.forall Choices (p\ sigma class c\
      p = comp class _ _ _ _ _, class-comp Cs class c, primary-field Cs c).

  pred parent-mode i:list comp, i:list inductive, i:inductive, i:list comp,
      o:view-registration.
  parent-mode Cs Parents P Ps Mode :-
    preserves-base Cs Ps, !,
    if (std.mem Parents P)
      (Plain = coercion-view, Canonical = coercion-canonical-view)
      (Plain = explicit-view, Canonical = canonical-view),
    if (preserves-choices Cs Ps) (Mode = Canonical) (Mode = Plain).
  parent-mode _ _ _ _ explicit-view.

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

  pred minks.packing-for i:gref, i:option gref, o:gref.
  minks.packing-for F Parent Pack :-
    minks.packing-rules F Rules, std.mem Rules (pr Parent Pack).

  % Each ancestor gives a total plan on its fields. Only copied
  % projections participate in reverse inference.
  pred pack-from-parent i:id, i:inductive, i:list comp, i:list gref,
      i:inductive, o:constant.
  pack-from-parent Child I Cs Fields P Pack :-
    coq.gref->id (indt P) PName, Name is Child ^ "Of" ^ PName,
    map-into P Cs Xs, minks.stored-projections P Ps, std.zip Xs Ps Links,
    pack-fields I Cs P Links Body, declare-map Name Body Pack,
    if (Links = [_ | _], parent-instance P Ty,
        open-fields P Ty (ps\ preserves-base Cs ps)) (
      std.zip {std.map Cs comp-var} Fields ByVar,
      std.map2 Xs Ps (x\q\e\ sigma f\ std.mem ByVar (pr x f), e = pr f q) Patterns,
      minks.packing (const Pack) Patterns) true.

  % Only single-base layouts with class fields can be completed.
  pred packing-layout i:inductive, i:list comp, i:list gref.
  packing-layout I Cs Fields :-
    primary-base Cs Base, std.forall Cs (c\ c = Base ; instance-field c), !,
    coq.env.indt I tt _ _ _ [Ctor] _,
    std.mem {std.zip Cs Fields} (pr Base Projection),
    minks.packing-layout (indc Ctor) Projection Fields.
  packing-layout _ _ _.

  % Both layouts must contribute a field. Any missing target component
  % must be a leaf so instance search cannot change later field types.
  pred overlap-plan i:inductive, i:list comp, i:list comp, o:list (pair term gref).
  overlap-plan S Src Dst Links :-
    preserves-base Dst Src,
    minks.stored-projections S Ps,
    std.map-filter {std.zip Src Ps} (row\link\ sigma k p d\
      row = pr (comp k _ _ _ _ _) p, class-comp Dst k d,
      link = pr {comp-var d} p) Links,
    std.length Links N, N < {std.length Src}, N < {std.length Dst},
    std.forall Dst (c\ sigma x\ comp-var c x,
      if (std.mem Links (pr x _)) true
        (not (std.exists Dst (d\ occurs x {comp-type d})))).

  % Use the discharged parameters in the same positions on both sides.
  pred overlap-body i:inductive, i:inductive, i:term, i:list term, o:term.
  overlap-body S T (prod N Ty B) Rev (fun N Ty Rest) :- !,
    @pi-decl N Ty x\ overlap-body S T (B x) [x | Rev] (Rest x).
  overlap-body S T _ Rev Term :-
    std.rev Rev Args,
    active-family S Args ==> active-family T Args ==>
    family-global S (indt S) ST, family-global T (indt T) TT,
    open-fields S ST (src\ open-fields T TT (dst\ sigma links\
      overlap-plan S src dst links, pack-fields T dst S links Term)).

  minks.overlap (pr F P) Term :-
    minks.same-key F P,
    minks.stored-slot F (pr T _), minks.stored-slot P (pr S _),
    coq.env.typeof (indt S) Ty, overlap-body S T Ty [] Term,
    coq.typecheck Term _ ok.

  pred register-packed-projection i:bool, i:constant, i:gref.
  register-packed-projection Guarded C Target :-
    minks.projection-hint (const C) Target Guarded,
    coq.TC.declare-instance (const C) 4.

  pred register-base i:constant.
  register-base P :-
    @global! => @reversible! => coq.coercion.declare (coercion (const P) _ _ _).

  % All mixin projections share the same registration policy.
  % Only the primary whole base supplies a coercion.
  % Rocq tries newer equivalent hints first. Register in reverse layout
  % order to keep the first field available first at equal priority.
  pred register-fields i:(pred i:constant, i:gref), i:list comp, i:list (pair comp constant).
  register-fields Register Cs Fields :-
    std.forall {std.rev Fields} (f\ sigma c p ref\ f = pr c p,
      if (instance-field c)
        (c = comp _ _ _ (some ref) _ _, Register p ref)
        (if (primary-base Cs c) (register-base p) true)).

  pred generate-views i:id, i:list inductive, i:list inductive, i:list comp, i:inductive,
      o:list struct-conversion, o:list constant.
  generate-views N Parents Ancestors Cs I Views Packers :-
    family-global I (indt I) ChildTy,
    minks.stored-projections I Ps,
    std.map2 Cs Ps (c\p\r\ sigma c'\ p = const c', r = pr c c') Fields,
    register-fields (register-packed-projection tt) Cs Fields,
    std.map-filter Fields (f\p\ sigma c projection\ f = pr c projection,
      instance-field c, p = const projection) Guarded,
    if (Guarded = []) true (minks.guard-fields Guarded),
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
    std.map Ancestors (pack-from-parent N I Cs Ps) Packers,
    packing-layout I Cs Ps.
}}.
