From elpi Require Import elpi.
From Minks Require Import Spec.

(** * Mixin declarations

    A mixin records ordinary parameters and selected dependencies.
    The parameter order comes from the Rocq type. *)

Elpi Command minks.mixin.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate lp:{{
  typeabbrev witness-row (pair id (pair bool (list id))).
  pred minks.order-witnesses i:list witness-row, o:list id.
  typeabbrev export-field (pair id (pair bool gref)).
  typeabbrev parent-shape (pair (list role) (option (pair gref (list export-field)))).

  % Read both the native input shape and the requirements from the same
  % registered parent. Ordinary binder positions do not request witnesses.
  pred parent-info i:gref, o:parent-shape, o:list selection.
  parent-info P (pr Roles (some (pr (indc Ctor) Fields))) Requirements :-
    mixin-combination P _ _ Parts Ctor, !,
    P = indt I, coq.env.indt I tt N _ _ _ _,
    coq.env.typeof (indc Ctor) Ty, export-heads Ty N Heads,
    std.map2 Parts Heads export-field-info Fields,
    std.map2 Fields Heads (f\h\r\ r = pr f h) Indexed,
    std.map-filter Indexed (row\out\ sigma k head proj\
      row = pr (pr k (pr _ proj)) (some head),
      out = pr head (some (pr k proj))) Requirements,
    std.map {std.iota N} (_\r\ r = none) Roles.
  parent-info P (pr Roles none) Requirements :-
    P = indt I, mixin-bindings I _ Bindings,
    std.map Bindings canonical-binding Canonical,
    std.map Canonical (b\r\ sigma key\ if (b = some (pr _ key)) (r = some key) (r = none)) Roles,
    std.map-filter Canonical (b\s\ b = some s) Inherited,
    std.append Inherited [pr P none] Requirements.

  pred canonical-binding i:option selection, o:option selection.
  canonical-binding (some (pr H (some (pr K P)))) (some (pr H (some (pr K Origin)))) :- !,
    projection-origin P Origin.
  canonical-binding B B.

  % Different projections of the same component are one choice, not two.
  pred add-role i:selection, i:list selection, o:list selection.
  add-role (pr H none) Seen Seen :- std.mem Seen (pr H none), !.
  add-role (pr H (some (pr _ P))) Seen Seen :-
    std.mem Seen (pr H (some (pr _ P))), !.
  add-role R Seen [R | Seen].

  pred choices-for i:list selection, i:selection, o:pair gref (list (option (pair id gref))).
  choices-for All (pr H none) (pr H Choices) :-
    std.map-filter All (r\k\ sigma key\ r = pr H (some key), k = some key) Keys,
    Keys = [_ | _], std.append Keys [none] Choices.

  typeabbrev choice-row (pair gref (list (option (pair id gref)))).
  typeabbrev checked-choice (pair (list gref) minks-checked-plan).
  pred fewer-fresh i:list gref, i:list gref.
  fewer-fresh A B :- not (A = B), std.forall A (h\ std.mem! B h).

  % Keep all inclusion-maximal sharing assignments, pruning only when
  % even the partial assignment is dominated. Two fully shared plans
  % cannot be dominated and already establish ambiguity.
  pred search-plans i:list parent-shape, i:list choice-row, i:list selection,
    i:list gref, i:list checked-choice, o:list checked-choice.
  search-plans _ _ _ Fresh Seen Seen :-
    std.mem Seen (pr F _), fewer-fresh F Fresh, !.
  search-plans Shapes [] Chosen Fresh Seen Out :-
    if (minks.check-parents Shapes Chosen Plan)
      (if (Fresh = [], std.mem Seen (pr [] _))
         (coq.error "Ambiguous inherited mixin: multiple compatible component selections.") true,
       std.filter Seen (p\ sigma f\ p = pr f _, not (fewer-fresh Fresh f)) Keep,
       Out = [pr Fresh Plan | Keep])
      (Out = Seen).
  search-plans Shapes [pr H Choices | More] Chosen Fresh Seen Out :-
    std.fold Choices Seen (key\best\next\ sigma f\
      if (key = none) (f = [H | Fresh]) (f = Fresh),
      search-plans Shapes More [pr H key | Chosen] f best next) Out.

  minks.plan-parents Parents (pr Plan Order) :-
    std.map Parents (p\row\ sigma s r\ parent-info p s r, row = pr s r) Info,
    std.unzip Info Shapes Branches,
    std.fold {std.flatten Branches} [] add-role Roles,
    std.map-filter Roles (choices-for Roles) Choices,
    search-plans Shapes Choices [] [] [] Best,
    (Best = [pr _ Plan] ; Best = [_, _ | _],
      coq.error "Ambiguous inherited mixin: multiple compatible component selections."),
    minks.witness-rows Plan Rows,
    std.assert! (minks.order-witnesses Rows Order) "Cyclic inherited mixin dependencies.".

  % The mixin heads of the fields of an export constructor.
  pred export-heads i:term, i:int, o:list (option gref).
  export-heads (let _ _ V B) N Hs :- !, export-heads (B V) N Hs.
  export-heads (prod _ _ B) N Hs :- N > 0, !, M is N - 1, pi x\ export-heads (B x) M Hs.
  export-heads (prod _ T B) 0 [H | Hs] :- !, mixin-head T H, pi x\ export-heads (B x) 0 Hs.
  export-heads _ 0 [].

  pred export-field-info i:pair id constant, i:option gref, o:export-field.
  export-field-info (pr K P) Head (pr K (pr Ordinary Origin)) :-
    projection-origin (const P) Origin,
    if (Head = none) (Ordinary = tt) (Ordinary = ff).

  % The heads of the witness binders, in order.
  pred witness-heads i:term, i:list (option selection), o:list gref.
  witness-heads (let _ _ V B) Bs Hs :- !, witness-heads (B V) Bs Hs.
  witness-heads (prod _ _ B) [none | Bs] Hs :- !, pi x\ witness-heads (B x) Bs Hs.
  witness-heads (prod _ T B) [some _ | Bs] [H | Hs] :- !,
    mixin-head T (some H), pi x\ witness-heads (B x) Bs Hs.
  witness-heads _ [] [].

  % Only references to still-pending binders block a candidate.
  pred ready-witness i:list witness-row, o:bool, o:id.
  ready-witness Pending Shared Key :-
    std.mem Pending (pr Key (pr Shared Deps)),
    not (std.exists Deps (d\ std.lookup Pending d _)).

  minks.order-witnesses [] [] :- !.
  minks.order-witnesses Pending [Key | Order] :-
    if (ready-witness Pending tt Key) true (ready-witness Pending _ Key),
    !, std.filter Pending (row\ not (row = pr Key _)) Rest,
    minks.order-witnesses Rest Order.

  pred register-mixin i:gref, i:list (option selection), i:list gref.
  register-mixin Ref Bindings Expected :-
    coq.gref->id Ref Name,
    if (coq.TC.class? Ref) true (coq.error "Expected a class:" Name),
    coq.env.typeof Ref Raw,
    % Eliminate applied lambdas before reading dependencies; keep named heads.
    (@redflags! coq.redflags.beta => coq.reduction.lazy.norm Raw Ty),
    std.assert! (witness-heads Ty Bindings Actual)
      "Expected ordinary parameters and registered mixin dependencies",
    if (Actual = Expected) true
      (coq.error "The generated class has different witness parameters:" Actual Expected).

  main [] :-
    if (minks.registration (pr I (pr Parents Bindings))) true
      (coq.error "Use Minks.Mixin to declare and register a mixin."),
    std.map-filter Bindings (b\head\ b = some (pr head _)) Expected,
    Data = primitive Parents Bindings,
    (declared (indt I) Data => (mixin-bindings I _ Full, register-mixin (indt I) Full Expected)),
    coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ (declared (indt I) Data)).
}}.
Elpi Accumulate Db minks.flat.db.
