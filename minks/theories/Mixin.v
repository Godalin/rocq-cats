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
  typeabbrev parent-entry (pair int (pair gref parent-shape)).

  % ---------------------------------------------------------------------
  % Plans: the inherited binders under the elaborated header.

  % An inherited binder: variable, mixin head (none for an ordinary field
  % of an export), selected identity, written key, name, type, and whether
  % a later parent shares it.
  kind inherited type.
  type inherited term -> option gref -> option (pair id gref) -> option id -> id ->
    term -> bool -> inherited.

  % A parent view: variable, name, value and type.
  kind view type.
  type view term -> id -> term -> term -> view.

  % Inherited binders and views in introduction order, and the names in use.
  kind plan type.
  type plan list inherited -> list view -> list id -> plan.

  % The selected plan reports its errors; a trial plan fails instead.
  pred strict-plan.
  pred plan-fail i:string.
  plan-fail Message :- strict-plan, !, coq.error Message.

  pred same-selection i:option (pair id gref), i:option (pair id gref).
  same-selection none none.
  same-selection (some (pr _ P)) (some (pr _ P)).

  % The variable and type of the binder with the same identity: mixin head
  % and selected key.
  pred find-inherited i:list inherited, i:option gref, i:option (pair id gref), o:term, o:term.
  find-inherited Is Head Key X Ty :-
    std.mem Is I, I = inherited X Head S _ _ Ty _, same-selection S Key, !.

  pred share i:list inherited, i:term, o:list inherited.
  share Is X Out :-
    std.map Is (i\o\ sigma H S W N T\ if (i = inherited X H S W N T _)
      (o = inherited X H S W N T tt) (o = i)) Out.

  % A shared component must accept the type of each later use.
  pred share-type i:term, i:term.
  share-type Old New :-
    if (coq.unify-leq Old New ok) true (
      coq.term->string Old A, coq.term->string New B,
      if (A = B)
        (Message is "Inherited universe instances disagree for a shared mixin: " ^ A)
        (Message is "Incompatible uses of a shared inherited mixin: " ^ A ^ " and " ^ B),
      plan-fail Message).

  pred lower-first i:string, o:string.
  lower-first S T :-
    N is size S, N > 0, C is rhc (substring S 0 1), C >= 65, C =< 90, !,
    T is chr (C + 32) ^ substring S 1 (N - 1).
  lower-first S S.

  pred head-name i:gref, o:id.
  head-name Ref Name :- coq.gref->id Ref Id, lower-first Id Name.

  % The names written in an elaborated argument stay free of new binders.
  pred term-ref i:term, o:gref.
  term-ref (global R) R.
  term-ref (pglobal R _) R.
  term-ref (app L) R :- std.mem L T, term-ref T R.
  term-ref (fun _ T B) R :- term-ref T R ; pi x\ term-ref (B x) R.
  term-ref (prod _ T B) R :- term-ref T R ; pi x\ term-ref (B x) R.
  term-ref (let _ T V B) R :- term-ref T R ; term-ref V R ; pi x\ term-ref (B x) R.
  term-ref (match T P Bs) R :- term-ref T R ; term-ref P R ; (std.mem Bs B, term-ref B R).
  term-ref (fix _ _ T B) R :- term-ref T R ; pi x\ term-ref (B x) R.

  pred value-names i:term, i:list id, o:list id.
  value-names T Rs Out :-
    std.findall (term-ref T _) Found,
    std.map Found (f\n\ sigma r\ f = term-ref _ r, coq.gref->id r n) Names,
    std.append Names Rs Out.

  pred beta i:term, o:term.
  beta T U :- (@redflags! coq.redflags.beta => coq.reduction.lazy.norm T U).

  % A witness parameter: reuse the binder with the same identity, or
  % introduce one named after its written key or its mixin head.
  pred add-witness i:term, i:option (pair id gref), i:list selection,
    i:plan, i:(plan -> term -> prop).
  add-witness Raw Written Choices (plan Is Vs Rs) K :-
    beta Raw Ty,
    std.assert! (mixin-head Ty (some H))
      "Expected a parent mixin parameter indexed by earlier parameters.",
    if (Written = some _) (Selected = Written)
      (if (std.mem Choices (pr H S), !) (Selected = S) (Selected = none)),
    if (find-inherited Is (some H) Selected X Old)
      (share-type Old Ty, share Is X Shared, K (plan Shared Vs Rs) X)
      (if (Written = some (pr Key _)) (Base = Key) (head-name H Base),
       minks.fresh-id Base Rs N, coq.id->name N Name,
       @pi-decl Name Ty x\
         K (plan {std.append Is [inherited x (some H) Selected {written Written} N Ty ff]}
           Vs [N | Rs]) x).

  pred written i:option (pair id gref), o:option id.
  written (some (pr K _)) (some K).
  written none none.

  % An ordinary field of an export is shared by key.
  pred add-ordinary i:term, i:pair id gref, i:plan, i:(plan -> term -> prop).
  add-ordinary Ty (pr Key P) (plan Is Vs Rs) K :-
    if (find-inherited Is none (some (pr Key P)) X Old)
      (share-type Old Ty, share Is X Shared, K (plan Shared Vs Rs) X)
      (minks.fresh-id Key Rs N, coq.id->name N Name,
       @pi-decl Name Ty x\
         K (plan {std.append Is [inherited x none (some (pr Key P)) (some Key) N Ty ff]}
           Vs [N | Rs]) x).

  pred inherit i:list parent-entry, i:list selection, i:plan, i:(plan -> prop).
  inherit [] _ P K :- K P.
  inherit [pr I (pr Ref Shape) | Ps] Choices P K :-
    inherit-parent I Ref Shape Choices P (p\ inherit Ps Choices p K).

  % Elaborate the written arguments in the current scope, with earlier
  % views unfolded, then add the parameters of the parent in order.
  pred inherit-parent i:int, i:gref, i:parent-shape, i:list selection, i:plan, i:(plan -> prop).
  inherit-parent I Ref (pr Roles Combination) Choices (plan Is Vs Rs) K :-
    std.map Roles (r\b\ if (r = none) (b = ff) (b = tt)) Mask,
    minks.parent-values I Mask Head Raw Diagnostic,
    if (Diagnostic = ok) true (Diagnostic = error Message, plan-fail Message),
    std.map Vs (v\c\ sigma x b\ v = view x _ b _, c = (copy x b :- !)) Defs,
    (Defs => std.map Raw (t\u\ copy t u) Values),
    std.fold Values Rs value-names Reserved,
    coq.typecheck Head Ty ok,
    add-params Ty Roles Values Ref Head Combination Choices [] (plan Is Vs Reserved) K.

  pred add-params i:term, i:list role, i:list term, i:gref, i:term,
    i:option (pair gref (list export-field)), i:list selection, i:list term, i:plan, i:(plan -> prop).
  add-params (let _ _ V B) Rs Vs Ref Head C Ch In P K :- !,
    add-params (B V) Rs Vs Ref Head C Ch In P K.
  add-params (prod _ T B) [some Key | Rs] Vs Ref Head C Ch In P K :- !,
    add-witness T Key Ch P (p\x\ add-params (B x) Rs Vs Ref Head C Ch [x | In] p K).
  add-params (prod _ _ B) [none | Rs] [V | Vs] Ref Head C Ch In P K :- !,
    add-params (B V) Rs Vs Ref Head C Ch [V | In] P K.
  add-params (sort _) [] [] _ Head none Ch In P K :- !,
    coq.mk-app Head {std.rev In} Ty, add-witness Ty none Ch P (p\_\ K p).
  add-params (sort _) [] [] Ref Head (some (pr (indc Ctor) Fields)) _ In P K :- !,
    expand-export Ref Head Ctor Fields {std.rev In} P K.
  add-params _ _ _ Ref _ _ _ _ _ _ :-
    coq.error "The parent mixin parameters do not match its Minks declaration:" Ref.

  % An export contributes its remaining fields and a view that rebuilds it.
  pred expand-export i:gref, i:term, i:constructor, i:list export-field, i:list term,
    i:plan, i:(plan -> prop).
  expand-export Ref Head Ctor Fields Inputs P K :-
    if (Head = pglobal _ U)
      ((@uinstance! U => coq.env.typeof (indc Ctor) CtorTy), CtorHead = pglobal (indc Ctor) U)
      (coq.env.typeof (indc Ctor) CtorTy, CtorHead = global (indc Ctor)),
    coq.subst-prod Inputs CtorTy FieldTys,
    expand-fields FieldTys Fields [] P (p\args\ add-view Ref CtorHead {std.append Inputs args} p K).

  pred expand-fields i:term, i:list export-field, i:list term, i:plan,
    i:(plan -> list term -> prop).
  expand-fields (prod _ T B) [pr Key (pr tt P) | Fs] Acc Plan K :- !,
    add-ordinary T (pr Key P) Plan (p\x\ expand-fields (B x) Fs [x | Acc] p K).
  expand-fields (prod _ T B) [pr Key (pr ff P) | Fs] Acc Plan K :- !,
    add-witness T (some (pr Key P)) [] Plan (p\x\ expand-fields (B x) Fs [x | Acc] p K).
  expand-fields _ [] Acc Plan K :- !, K Plan {std.rev Acc}.
  expand-fields _ _ _ _ _ :- coq.error "The exported mixin does not match its component metadata.".

  % Each parent is elaborated at a fresh universe instance, so views are
  % compared without their instances.
  pred same-view i:term, i:term.
  same-view A B :-
    (pi r u\ (copy (pglobal r u) (global r) :- !)) => (copy A C, copy B C).

  % Identical views are introduced once.
  pred add-view i:gref, i:term, i:list term, i:plan, i:(plan -> prop).
  add-view Ref CtorHead Args (plan Is Vs Rs) K :-
    coq.mk-app CtorHead Args Value,
    if (std.mem Vs (view _ _ Old _), same-view Old Value, !) (K (plan Is Vs Rs))
      (if (coq.typecheck Value Ty ok) true
         (plan-fail {std.string.concat " " ["Ill-typed view of", {coq.gref->id Ref}]}),
       head-name Ref Base, minks.fresh-id Base Rs N, coq.id->name N Name,
       @pi-def Name Ty Value x\ K (plan Is {std.append Vs [view x N Value Ty]} [N | Rs])).

  % ---------------------------------------------------------------------
  % The selected plan as a telescope over the header.

  % Witnesses follow their dependencies, shared ones first. Only
  % references to still-pending binders block a candidate.
  typeabbrev witness-row (pair id (pair bool (list id))).
  pred minks.order-witnesses i:list witness-row, o:list id.

  pred ready-witness i:list witness-row, o:bool, o:id.
  ready-witness Pending Shared Key :-
    std.mem Pending (pr Key (pr Shared Deps)),
    not (std.exists Deps (d\ std.lookup Pending d _)).

  minks.order-witnesses [] [] :- !.
  minks.order-witnesses Pending [Key | Order] :-
    if (ready-witness Pending tt Key) true (ready-witness Pending _ Key),
    !, std.filter Pending (row\ not (row = pr Key _)) Rest,
    minks.order-witnesses Rest Order.

  pred witness-row i:list inherited, i:inherited, o:witness-row.
  witness-row Is (inherited _ _ _ _ N Ty S) (pr N (pr S Deps)) :-
    std.map-filter Is (i\d\ sigma y\ i = inherited y _ _ _ d _ _, occurs y Ty) Deps.

  pred order-inherited i:list inherited, o:list inherited.
  order-inherited Is Ordered :-
    std.map Is (witness-row Is) Rows,
    std.assert! (minks.order-witnesses Rows Order) "Cyclic inherited mixin dependencies.",
    std.map Order (named-inherited Is) Ordered.

  pred named-inherited i:list inherited, i:id, o:inherited.
  named-inherited Is N I :- std.mem Is I, I = inherited _ _ _ _ N _ _, !.

  pred abstract i:term, i:term, o:term -> term.
  abstract X T F :- pi y\ (copy X y :- !) => copy T (F y).

  pred close i:list inherited, i:list view, o:term.
  close [] [] (sort prop).
  close [] [view X N V Ty | Vs] (let Name Ty V F) :-
    close [] Vs T, coq.id->name N Name, abstract X T F.
  close [inherited X _ _ _ N Ty _ | Is] Vs (prod Name Ty F) :-
    close Is Vs T, coq.id->name N Name, abstract X T F.

  % Inherited component keys keep their spelling.
  pred keep-key i:inherited.
  keep-key (inherited _ _ _ (some Key) Name _ _) :- not (Key = Name), !,
    coq.error {std.string.concat "" ["Inherited component key ", Key,
      " is already in scope; its parameter cannot be renamed."]}.
  keep-key _.

  pred finish-plan i:plan, o:term, o:list bool, o:list (option selection).
  finish-plan (plan Is Vs _) Telescope Mask Roles :-
    std.forall Is keep-key,
    order-inherited Is Ordered,
    close Ordered Vs Telescope,
    std.map Ordered (i\b\ if (i = inherited _ (some _) _ _ _ _ _) (b = tt) (b = ff)) Mask,
    std.map Ordered (i\r\ sigma H S\ if (i = inherited _ (some H) S _ _ _ _)
      (r = some (pr H S)) (r = none)) Roles.

  % ---------------------------------------------------------------------
  % Selection: the unique inclusion-maximal sharing assignment.

  pred feasible i:list parent-entry, i:list id, i:list selection.
  feasible Parents Reserved Chosen :-
    not (not (inherit Parents Chosen (plan [] [] Reserved) (_\ true))).

  typeabbrev checked-choice (pair (list gref) (list selection)).

  % Enumerate the legal assignments with the heads they leave fresh,
  % skipping a partial assignment once it is dominated: choosing more
  % only adds fresh heads.
  pred search-plans i:list parent-entry, i:list id, i:list choice-row, i:list selection,
    i:list gref, i:list checked-choice, o:list checked-choice.
  search-plans _ _ _ _ Fresh Seen Seen :-
    std.mem Seen (pr F _), fewer-fresh F Fresh, !.
  search-plans Parents Reserved [] Chosen Fresh Seen Out :-
    if (feasible Parents Reserved Chosen) (Out = [pr Fresh Chosen | Seen]) (Out = Seen).
  search-plans Parents Reserved [pr H Choices | More] Chosen Fresh Seen Out :-
    std.fold Choices Seen (key\best\next\ sigma f\
      if (key = none) (f = [H | Fresh]) (f = Fresh),
      search-plans Parents Reserved More [pr H key | Chosen] f best next) Out.

  pred select-plan i:list parent-entry, i:list id, i:list choice-row, o:list selection.
  select-plan _ _ [] [] :- !.
  select-plan Parents Reserved Choices Chosen :-
    search-plans Parents Reserved Choices [] [] [] Legal,
    select-candidate maximal-sharing Legal Result,
    if (Result = chosen Chosen) true (
      if (Result = no-choice)
        % Report the failure of the plan that shares nothing optional.
        (std.map Choices (c\s\ sigma h\ c = pr h _, s = pr h none) Chosen)
        (coq.error "Ambiguous inherited mixin: multiple compatible component selections.")).

  pred plan-mixin i:list id, i:list gref, o:term, o:list bool, o:list (option selection).
  plan-mixin Header Parents Telescope Mask Roles :-
    std.map Parents (p\row\ sigma s r\ parent-info p s r, row = pr s r) Info,
    std.unzip Info Shapes Branches,
    std.fold {std.flatten Branches} [] add-role Selections,
    std.map-filter Selections (choices-for Selections) Choices,
    std.length Parents Count,
    std.map2 {std.iota Count} {std.zip Parents Shapes} (i\p\e\ e = pr i p) Entries,
    coq.env.section-variables Section,
    std.map Section (c\n\ coq.gref->id (const c) n) SectionNames,
    std.append Header SectionNames Reserved,
    select-plan Entries Reserved Choices Chosen,
    strict-plan => inherit Entries Chosen (plan [] [] Reserved)
      (p\ finish-plan p Telescope Mask Roles).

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

  % Plan and declare the class under the elaborated header.
  pred open-header i:arity, i:list id, i:list gref, o:inductive, o:list (option selection).
  open-header (parameter N _ Ty Rest) Names Parents I Bindings :- !,
    coq.id->name N Name,
    @pi-decl Name Ty x\ open-header (Rest x) [N | Names] Parents I Bindings.
  open-header (arity _) Rev Parents I Bindings :-
    std.rev Rev Header,
    plan-mixin Header Parents Telescope Mask Inherited,
    minks.declare-class Telescope Mask I,
    std.map Header (_\r\ r = none) Ordinary,
    std.append Ordinary Inherited Bindings.

  main [upoly-const-decl _ none Arity _] :- !,
    minks.mixin-parents Parents,
    open-header Arity [] Parents I Bindings,
    std.map-filter Bindings (b\head\ b = some (pr head _)) Expected,
    Data = primitive Parents Bindings,
    (declared (indt I) Data => (mixin-bindings I _ Full, register-mixin (indt I) Full Expected)),
    coq.elpi.accumulate execution-site "minks.flat.db" (clause _ _ (declared (indt I) Data)).
  main _ :- coq.error "Use Minks.Mixin to declare and register a mixin.".
}}.
Elpi Accumulate Db minks.flat.db.
