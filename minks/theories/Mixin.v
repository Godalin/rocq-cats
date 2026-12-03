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
  typeabbrev selection (pair gref (option (pair id gref))).

  % Read both the native input shape and the requirements from the same
  % registered parent. Ordinary binder positions do not request witnesses.
  pred parent-info i:gref, o:parent-shape, o:list selection.
  parent-info P (pr Roles (some (pr (indc Ctor) Fields))) Requirements :-
    mixin-combination P _ _ Parts Ctor Origins, !,
    std.map2 Parts Origins export-field-info Fields,
    std.zip Parts Fields Indexed,
    std.map-filter Indexed (row\out\ sigma k head proj\
      row = pr (slot k (mixin-kind head) _) (pr _ (pr _ proj)),
      out = pr head (some (pr k proj))) Requirements,
    P = indt I, coq.env.indt I tt N _ _ _ _,
    std.map {std.iota N} (_\r\ r = none) Roles.
  parent-info P (pr Roles none) Requirements :-
    P = indt I, mixin-roles I _ StoredRoles, std.map StoredRoles canonical-role Roles, mixin-spec P _ Params,
    std.zip Roles Params Indexed,
    std.map-filter Indexed (row\out\ sigma key param head\
      row = pr (some key) param, mixin-head param head, out = pr head key) Inherited,
    std.append Inherited [pr P none] Requirements.

  pred canonical-role i:role, o:role.
  canonical-role (some (some (pr K P))) (some (some (pr K Origin))) :- !,
    projection-origin P Origin.
  canonical-role R R.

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

  pred export-field-info i:component, i:constant, o:export-field.
  export-field-info (slot K Kind _) P (pr K (pr Ordinary Origin)) :-
    projection-origin (const P) Origin,
    if (Kind = native-kind _) (Ordinary = tt) (Ordinary = ff).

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

  pred register-mixin i:gref, i:list int, i:list gref.
  register-mixin Ref Values Expected :-
    coq.gref->id Ref Name,
    if (coq.TC.class? Ref) true (coq.error "Expected a class:" Name),
    std.assert! (read-mixin Ref Values Params)
      "Expected ordinary parameters and registered mixin dependencies",
    std.map-filter Params mixin-head Actual,
    if (Actual = Expected) true
      (coq.error "The generated class has different witness parameters:" Actual Expected).

  pred role-args i:list argument, o:list role, o:list argument.
  role-args [str ":" | Rest] [] Rest.
  role-args [str "ordinary" | Args] [none | Rs] Rest :- role-args Args Rs Rest.
  role-args [str "witness" | Args] [some none | Rs] Rest :- role-args Args Rs Rest.
  role-args [str "selected", str K, str Projection | Args] [some (some (pr K P)) | Rs] Rest :-
    coq.locate Projection P, role-args Args Rs Rest.

  pred parent-args i:list argument, o:list gref, o:list argument.
  parent-args [str ":" | Rest] [] Rest :- !.
  parent-args [str Name | Args] [P | Ps] Rest :- coq.locate Name P, parent-args Args Ps Rest.

  main [str Name | Args] :-
    attributes Attrs,
    if (std.mem Attrs (attribute "minks.declaration" _)) true
      (coq.error "Use Minks.Mixin to declare and register a mixin."),
    coq.locate Name (indt I),
    role-args Args Roles Tail, parent-args Tail Parents Witnesses,
    std.map Witnesses (w\r\ sigma n\ w = str n, coq.locate n r) Expected,
    Data = primitive Parents Roles,
    (declared (indt I) Data => (mixin-header I _ Values, register-mixin (indt I) Values Expected)),
    coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ (declared (indt I) Data)).
}}.
Elpi Accumulate Db minks.flat.db.
