From elpi Require Import elpi.
From Minks Require Import Spec Component Flat.
From Minks Require Search.

(** * Inference for packed structures

    Register direct coercions and select projection equations for the
    fallback hook. Explicit packers exist independently of their
    use during unification. *)

Elpi File minks.resolve lp:{{
  % A parent with a different primary base would give an implicit path
  % to a secondary value, even if the two values have the same type.
  pred preserves-base i:list comp, i:list comp.
  preserves-base Cs Ps :-
    if (primary-base Ps (comp Keys _ _ _ _ _))
      (primary-base Cs (comp Child _ _ _ _ _), meets Keys Child)
      true.

  % Use the application fixed by extends. This also handles equal layouts
  % without inferring target indices.
  pred ancestor-view i:inductive, i:term, i:list comp, i:inductive, o:struct-conversion.
  ancestor-view I ChildTy Cs P (conversion I P View) :-
    coq.gref->id (indt I) Child,
    (pi x\ sigma env\ self-env I Cs x env, assemble P Cs env (Body x)),
    declare-view Child ChildTy P Body View.

  % New views are not in the database until the command ends.
  % Whole-base projections are not maps between component layouts.
  pred layout-view i:list struct-conversion, i:inductive, o:inductive, o:constant.
  layout-view New S T C :-
    (std.mem New (conversion S T C) ; struct-view S T C),
    not (minks.stored-slot (const C) _).

  pred view-preserves-base i:inductive, i:inductive.
  view-preserves-base S T :-
    generic-context S (_\src\ generic-context T (_\dst\ preserves-base src dst)).

  % A path S -> M -> T factors the view only at the same target indices.
  % All three maps already copy the uniquely identified source fields.
  pred factored-view i:list struct-conversion, i:inductive, i:inductive, i:constant.
  factored-view New S T View :-
    layout-view New S M Left, not (M = T), layout-view New M T Right,
    view-preserves-base S M, view-preserves-base M T,
    coq.env.typeof (indt S) Ty, coq.env.global (indt S) Head,
    open-parameters Ty Head [] (_\source\ sigma mid target indirect\
      view-result View source target, view-result Left source mid,
      view-result Right mid indirect, coq.unify-eq target indirect ok).

  % Process both directions of discovery together. Inserting an
  % intermediate structure never revokes a previously published entry.
  pred register-covers i:list struct-conversion.
  register-covers New :-
    std.forall New (v\ sigma s t ref\ v = conversion s t ref,
      if (not (minks.stored-projections t []), view-preserves-base s t,
          not (factored-view New s t ref))
        (coq.CS.declare-instance (const ref)) true).

  % A closed source supplies projections in constructor order. Resolve
  % their origins after module substitution, without opening the fields.
  pred source-keys i:inductive, o:list (pair gref gref).
  source-keys S Rows :-
    minks.stored-projections S Ps,
    std.map Ps (p\r\ r = pr p {projection-origin p}) Rows.

  % A missing key rules out an inferred view before index matching.
  % A positive match still needs the full dependent conversion check.
  pred covers-keys i:inductive, i:inductive.
  covers-keys S T :-
    source-keys S Rows, minks.stored-projections T Qs,
    std.length Qs N, N < {std.length Rows},
    std.forall Qs (q\ std.mem Rows (pr _ {projection-origin q})).

  % Follow the exact indices of a declared ancestor, including equal
  % layouts. For an independent target, require a strict inclusion and
  % infer its indices by the same rule as a named structural view.
  minks.forward (pr F P) Term :-
    minks.same-key F P,
    minks.stored-slot F (pr T _), minks.stored-slot P (pr S _),
    if (struct-view S T View)
      (view-preserves-base S T, coq.env.global (const View) Term)
      (covers-keys S T, view-preserves-base S T, inferred-term S T Term _).

  % Enumerate static reverse rules for Inspect. A missing parent
  % projection denotes a bare base entry.
  pred minks.packing-for i:gref, i:option gref, o:gref.
  minks.packing-for F Parent Pack :-
    minks.packing-rules F Rules, std.mem Rules (pr Parent Pack).

  % Each ancestor gives a total plan on its fields. Only copied
  % projections participate in reverse inference.
  pred pack-from-parent i:id, i:inductive, i:list comp, i:list gref, i:list inductive,
      i:inductive, o:constant.
  pack-from-parent Child I Cs Fields Eligible P Pack :-
    coq.gref->id (indt P) PName, Name is Child ^ "Of" ^ PName,
    map-into P Cs Xs, minks.stored-projections P Ps, std.zip Xs Ps Links,
    pack-fields I Cs P Links Body, declare-map Name Body Pack,
    if (Links = [_ | _], std.mem Eligible P) (
      std.zip {std.map Cs comp-var} Fields ByVar,
      std.map2 Xs Ps (x\q\e\ sigma f\ std.mem ByVar (pr x f), e = pr f q) Patterns,
      minks.packing (const Pack) Patterns) true.

  % Only single-base layouts with class fields can be completed.
  pred packing-layout i:inductive, i:list comp, i:list gref.
  packing-layout I Cs Fields :-
    primary-base Cs Base, std.forall Cs (c\ c = Base ; instance-field c), !,
    coq.env.indt I tt _ _ _ [Ctor] _,
    std.mem {std.zip Cs Fields} (pr Base Projection),
    std.map Fields projection-origin Keys,
    minks.packing-layout (indc Ctor) Projection Fields Keys.
  packing-layout _ _ _.

  % Both layouts must contribute a field. On single-base layouts the
  % projection supplying the target base must have the source's bare
  % constructor rule. Only missing leaves can be left to instance search.
  pred overlap-plan i:inductive, i:list comp, o:list (pair term gref).
  overlap-plan S Dst Links :-
    source-keys S Rows,
    std.map-filter Rows (row\link\ sigma k p d\
      row = pr p k, class-comp Dst [origin k] d,
      link = pr {comp-var d} p) Links,
    primary-base Dst (comp _ _ _ _ Base _),
    std.mem Links (pr Base P), minks.packing-for P none _,
    std.length Links N, N < {std.length Rows}, N < {std.length Dst},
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
    family-global T (indt T) TT,
    open-fields T TT (dst\ sigma links\
      overlap-plan S dst links, pack-fields T dst S links Term).

  minks.overlap (pr F P) Term :-
    minks.same-key F P,
    minks.stored-slot F (pr T _), minks.stored-slot P (pr S _),
    coq.env.typeof (indt S) Ty, overlap-body S T Ty [] Term,
    coq.typecheck Term _ ok.

  % The named instance controls visibility. Guarded fields can also try
  % the progress check in Search. Extractions require a determined
  % source.
  pred register-packed-projection i:inductive, i:bool, i:constant, i:gref.
  register-packed-projection I Guarded C Target :-
    minks.projection-hint I (const C) Target Guarded,
    coq.TC.declare-instance (const C) 4.

  % A function result adds binders after the record argument.
  % Give Rocq both endpoints so it knows where that argument ends.
  pred register-base i:inductive, i:constant, i:term.
  register-base I P Ty :-
    if (Ty = prod _ _ _) (Edge = coercion (const P) _ (indt I) funclass)
      (Edge = coercion (const P) _ _ _),
    @global! => @reversible! => coq.coercion.declare Edge.

  % Run once for the packed record and again for each relative class.
  % Cs is always the complete layout, even if the class fixes its base.
  % Fields pairs the remaining components with this record's projections.
  % Only the primary whole base supplies a coercion.
  % Rocq tries newer equivalent hints first. Register in reverse layout
  % order to keep the first field available first at equal priority.
  pred register-fields i:inductive, i:(pred i:constant, i:gref),
      i:list comp, i:list (pair comp constant).
  register-fields I Register Cs Fields :-
    std.forall {std.rev Fields} (f\ sigma c p ref\ f = pr c p,
      if (instance-field c)
        (c = comp _ _ _ (some ref) _ _, Register p ref)
        (if (primary-base Cs c) (register-base I p {comp-type c}) true)).

  % Index these projections together. Keep their named instances for
  % visibility checks but let only the shared hints run them.
  pred indexed-fields i:inductive, i:bool, i:list comp, i:list (pair comp constant).
  indexed-fields I Fallback Cs Fields :-
    register-fields I (register-packed-projection I Fallback) Cs Fields,
    std.map-filter Fields (f\p\ sigma c projection\ f = pr c projection,
      instance-field c, p = const projection) Guarded,
    if (Guarded = []) true (minks.guard-fields Guarded).

  % Key views consume an identified field. Register the primary base
  % as usual, but do not select another key by reassembling from classes
  % or change the owner's class priorities by repeating its hints.
  pred minimal-layout i:inductive.
  pred field-inference i:inductive, i:list comp, i:list (pair comp constant), i:list gref.
  field-inference I Cs Fields _ :- minimal-layout I, !,
    register-fields I (_\_\ true) Cs Fields.
  field-inference I Cs Fields Ps :-
    indexed-fields I tt Cs Fields,
    packing-layout I Cs Ps.

  % Collect declared maps, the primary base projection and discovered
  % maps. Only declared direct parents can receive a parent coercion.
  % Compare all new layout maps together before indexing reverse rules.
  pred generate-views i:id, i:list inductive, i:list inductive, i:list comp, i:inductive,
      o:list struct-conversion, o:list constant.
  generate-views N Parents Ancestors Cs I Views Packers :-
    family-global I (indt I) ChildTy,
    minks.stored-projections I Ps,
    std.map2 Cs Ps (c\p\r\ sigma c'\ p = const c', r = pr c c') Fields,
    field-inference I Cs Fields Ps,
    std.map Ancestors
      (p\v\ std.assert! (ancestor-view I ChildTy Cs p v)
        "Could not generate an ancestor view") ParentViews,
    std.map-filter Fields (f\v\ sigma ty head base proj c\
      f = pr c proj, c = comp _ _ _ none _ ty, primary-base Cs c,
      coq.safe-dest-app ty head _, coq.env.global (indt base) head,
      v = conversion I base proj) BaseViews,
    std.append ParentViews BaseViews Declared,
    find-views I Declared OtherViews,
    coq.env.current-path Here,
    record-fact (flat-structure Here I),
    std.append Declared OtherViews Views,
    % Check the applied parents once for both directions of inference.
    std.filter Ancestors (p\ sigma ty\ parent-instance p ty,
      open-fields p ty (ps\ preserves-base Cs ps)) Eligible,
    std.forall ParentViews (v\ sigma p ref\ v = conversion I p ref,
      if (std.mem Parents p, std.mem Eligible p)
        (@global! => coq.coercion.declare (coercion (const ref) _ _ _)) true),
    register-covers {std.append ParentViews OtherViews},
    std.map Ancestors (pack-from-parent N I Cs Ps Eligible) Packers.
}}.
