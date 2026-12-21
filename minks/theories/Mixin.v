From elpi Require Import elpi.
From Minks Require Import Spec Component Selection.

(** * Mixin declarations

    A mixin records ordinary parameters and selected dependencies.
    The parameter order comes from the Rocq type. *)

Elpi Command minks.mixin.
Elpi Accumulate Db Header minks.flat.db.
Elpi Accumulate Plugin "minks.combinations".
Elpi Accumulate File minks.spec.
Elpi Accumulate File minks.component.
Elpi Accumulate File minks.selection.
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

  % Follow a reused projection back to its origin before comparing roles
  % contributed by different parents.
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

  % Branch only when a bare head has keyed alternatives. Keep a fresh
  % option so incompatible keys cannot force an invalid sharing.
  pred choices-for i:list selection, i:selection, o:pair gref (list (option (pair id gref))).
  choices-for All (pr H none) (pr H Choices) :-
    std.map-filter All (r\k\ sigma key\ r = pr H (some key), k = some key) Keys,
    Keys = [_ | _], std.append Keys [none] Choices.

  typeabbrev choice-row (pair gref (list (option (pair id gref)))).
  typeabbrev parent-entry (pair int (pair gref parent-shape)).

  % ---------------------------------------------------------------------
  % Plans: the inherited binders under the elaborated header.

  % A parent view: variable, name, value and type.
  kind view type.
  type view term -> id -> term -> term -> view.

  % The inherited components in introduction order, their binder names,
  % the variables a later requirement shared, the parent views and the
  % names in use. A component's key is the selected key, or its binder name
  % when the requirement shares no key.
  kind plan type.
  type plan list comp -> list (pair term id) -> list term -> list view -> list id -> plan.

  % The selected plan reports its errors; a trial plan fails instead.
  pred strict-plan.
  pred plan-fail i:string.
  plan-fail Message :- strict-plan, !, coq.error Message.

  % Share component C with a requirement of type Ty and identities Added.
  pred share-requirement i:comp, i:list identity, i:term, i:plan, i:(plan -> term -> prop).
  share-requirement C Added Ty (plan Cs Ns Ss Vs Rs) K :-
    C = comp _ _ _ _ X Old,
    if (share-comp Cs C Added Ty Shared) true (
      coq.term->string Old A, coq.term->string Ty B,
      if (A = B)
        (Message is "Inherited universe instances disagree for a shared mixin: " ^ A)
        (Message is "Incompatible uses of a shared inherited mixin: " ^ A ^ " and " ^ B),
      plan-fail Message),
    std.map Cs (c\d\ if (c = C) (d = Shared) (d = c)) Merged,
    K (plan Merged Ns [X | Ss] Vs Rs) X.

  % Introduce a component as a binder named after Base. A written key
  % keeps its spelling.
  pred introduce i:list identity, i:id, i:bool, i:option gref, i:id, i:term,
    i:plan, i:(plan -> term -> prop).
  introduce Class Key Written Head Base Ty (plan Cs Ns Ss Vs Rs) K :-
    minks.fresh-id Base Rs N,
    if (strict-plan, Written = tt, not (N = Base))
      (coq.error {std.string.concat "" ["Inherited component key ", Base,
         " is already in scope; its parameter cannot be renamed."]}) true,
    if (Key = "") (CompKey = N) (CompKey = Key),
    coq.id->name N Name,
    @pi-decl Name Ty x\
      K (plan {std.append Cs [comp Class CompKey [] Head x Ty]} [pr x N | Ns] Ss Vs [N | Rs]) x.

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

  % Reserve global names mentioned in parent inputs before introducing
  % binders that could capture them on re-elaboration.
  pred value-names i:term, i:list id, o:list id.
  value-names T Rs Out :-
    std.findall (term-ref T _) Found,
    std.map Found (f\n\ sigma r\ f = term-ref _ r, coq.gref->id r n) Names,
    std.append Names Rs Out.

  % A witness parameter. A keyed requirement is identified by the origin
  % of its key. An unkeyed one takes the key the plan chose for its head,
  % recording that choice by its declaration-local atom, or stays bare.
  pred requirement i:option (pair id gref), i:list selection, i:gref,
    o:list identity, o:list identity, o:id.
  requirement (some (pr Key P)) _ _ [origin P] [origin P] Key :- !.
  requirement none Choices H [origin P] [origin P, bare H] Key :-
    std.mem Choices (pr H (some (pr Key P))), !.
  requirement none _ H [bare H] [bare H] "".

  % Reuse the binder with the same identity, or introduce one named after
  % its written key or its mixin head.
  pred add-witness i:term, i:option (pair id gref), i:list selection,
    i:plan, i:(plan -> term -> prop).
  add-witness Raw Written Choices Plan K :-
    beta Raw Ty,
    std.assert! (mixin-head Ty (some H))
      "Expected a parent mixin parameter indexed by earlier parameters.",
    requirement Written Choices H Lookup Class Key, Plan = plan Cs _ _ _ _,
    if (class-comp Cs Lookup C) (share-requirement C Class Ty Plan K)
      (if (Written = some (pr Base _)) (Keep = tt) (head-name H Base, Keep = ff),
       introduce Class Key Keep (some H) Base Ty Plan K).

  % An ordinary field of an export is shared by the origin of its key.
  pred add-ordinary i:term, i:pair id gref, i:plan, i:(plan -> term -> prop).
  add-ordinary Ty (pr Key P) Plan K :-
    Plan = plan Cs _ _ _ _,
    if (class-comp Cs [origin P] C) (share-requirement C [origin P] Ty Plan K)
      (introduce [origin P] Key tt none Key Ty Plan K).

  % Thread one plan through the parents in source order. The continuation
  % keeps earlier binders in scope for later parent applications.
  pred inherit i:list parent-entry, i:list selection, i:plan, i:(plan -> prop).
  inherit [] _ P K :- K P.
  inherit [pr I (pr Ref Shape) | Ps] Choices P K :-
    inherit-parent I Ref Shape Choices P (p\ inherit Ps Choices p K).

  % Elaborate the written arguments in the current scope, with earlier
  % views unfolded, then add the parameters of the parent in order.
  pred inherit-parent i:int, i:gref, i:parent-shape, i:list selection, i:plan, i:(plan -> prop).
  inherit-parent I Ref (pr Roles Combination) Choices (plan Cs Ns Ss Vs Rs) K :-
    std.map Roles (r\b\ if (r = none) (b = ff) (b = tt)) Mask,
    minks.parent-values I Mask Head Raw Diagnostic,
    if (Diagnostic = ok) true (Diagnostic = error Message, plan-fail Message),
    std.map Vs (v\c\ sigma x b\ v = view x _ b _, c = (copy x b :- !)) Defs,
    (Defs => std.map Raw (t\u\ copy t u) Values),
    std.fold Values Rs value-names Reserved,
    coq.typecheck Head Ty ok,
    add-params Ty Roles Values Ref Head Combination Choices [] (plan Cs Ns Ss Vs Reserved) K.

  % Consume a written value only for an ordinary position. Witnesses come
  % from the chosen plan and local definitions are substituted
  % immediately.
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

  % Walk the native constructor and the recorded fields in lockstep.
  % Substitute each chosen value into all later field types.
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
  add-view Ref CtorHead Args (plan Cs Ns Ss Vs Rs) K :-
    coq.mk-app CtorHead Args Value,
    if (std.mem Vs (view _ _ Old _), same-view Old Value, !) (K (plan Cs Ns Ss Vs Rs))
      (if (coq.typecheck Value Ty ok) true
         (plan-fail {std.string.concat " " ["Ill-typed view of", {coq.gref->id Ref}]}),
       head-name Ref Base, minks.fresh-id Base Rs N, coq.id->name N Name,
       @pi-def Name Ty Value x\ K (plan Cs Ns Ss {std.append Vs [view x N Value Ty]} [N | Rs])).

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

  % Translate dependencies on bound variables to the fresh binder names
  % used by the ordering pass.
  pred witness-row i:list comp, i:list (pair term id), i:list term, i:comp, o:witness-row.
  witness-row Cs Ns Ss C (pr N (pr Shared Deps)) :-
    comp-var C X, std.lookup Ns X N,
    if (std.mem Ss X) (Shared = tt) (Shared = ff),
    comp-deps Cs {comp-type C} Ys, std.map Ys (std.lookup Ns) Deps.

  % Place reconstructed parent values in local definitions after the
  % witnesses. They consume no arguments in the resulting class.
  pred close-views i:list view, o:term.
  close-views [] (sort prop).
  close-views [view X N V Ty | Vs] (let Name Ty V F) :-
    close-views Vs T, coq.id->name N Name, pi y\ (copy X y :- !) => copy T (F y).

  % Derive the telescope, class binder mask and persistent roles from one
  % ordering. Only the telescope includes reconstructed parent views.
  pred finish-plan i:plan, o:term, o:list bool, o:list (option selection).
  finish-plan (plan Cs Ns Ss Vs _) Telescope Mask Roles :-
    std.map Cs (witness-row Cs Ns Ss) Rows,
    std.assert! (minks.order-witnesses Rows Order) "Cyclic inherited mixin dependencies.",
    std.map Order (n\c\ sigma x\ std.mem Ns (pr x n), with-var Cs x c) Ordered,
    close-comps Ordered (c\n\ sigma x i\ comp-var c x, std.lookup Ns x i, coq.id->name i n)
      {close-views Vs} Telescope,
    std.map Ordered (c\b\ if (c = comp _ _ _ (some _) _ _) (b = tt) (b = ff)) Mask,
    std.map Ordered registration-role Roles.

  % Only the selected keys are registered, never declaration-local atoms.
  pred registration-role i:comp, o:option selection.
  registration-role (comp Class Key _ (some H) _ _) (some (pr H Selected)) :- !,
    std.filter Class (i\ sigma o\ i = origin o) Origins,
    if (Origins = [origin P | _]) (Selected = some (pr Key P)) (Selected = none).
  registration-role _ none.

  % ---------------------------------------------------------------------
  % Selection: the unique inclusion-maximal sharing assignment.

  % Probe the whole inheritance chain under double negation so bindings
  % from a trial cannot affect the next assignment.
  pred feasible i:list parent-entry, i:list id, i:list selection.
  feasible Parents Reserved Chosen :-
    not (not (inherit Parents Chosen (plan [] [] [] [] Reserved) (_\ true))).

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

  % Reject incomparable best assignments. When no plan works, replay the
  % all-fresh choice in strict mode to report the failing requirement.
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

  % Collect alternatives across all parents before choosing any bare
  % witness. Replay the selected plan in declaration order under the
  % header.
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
    strict-plan => inherit Entries Chosen (plan [] [] [] [] Reserved)
      (p\ finish-plan p Telescope Mask Roles).

  % The mixin heads of the fields of an export constructor.
  pred export-heads i:term, i:int, o:list (option gref).
  export-heads (let _ _ V B) N Hs :- !, export-heads (B V) N Hs.
  export-heads (prod _ _ B) N Hs :- N > 0, !, M is N - 1, pi x\ export-heads (B x) M Hs.
  export-heads (prod _ T B) 0 [H | Hs] :- !, mixin-head T H, pi x\ export-heads (B x) 0 Hs.
  export-heads _ 0 [].

  % Use the source projection for identity and the actual constructor
  % field type to decide whether to introduce a witness or an ordinary
  % input.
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

  % Check the native class against the planned witness heads while the
  % declaration is still provisional. Commit its roles only after
  % success.
  pred register-mixin i:gref, i:list (option selection), i:list gref.
  register-mixin Ref Bindings Expected :-
    coq.gref->id Ref Name,
    if (coq.TC.class? Ref) true (coq.error "Expected a class:" Name),
    coq.env.typeof Ref Raw,
    % Eliminate applied lambdas before reading dependencies; keep named heads.
    beta Raw Ty,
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
    record-fact (declared (indt I) Data).
  main _ :- coq.error "Use Minks.Mixin to declare and register a mixin.".
}}.
Elpi Accumulate Db minks.flat.db.
