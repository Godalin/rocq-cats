From elpi Require Import elpi.
From Minks Require Import Spec.

(** * Checked component contexts

    Read record fields as bound variables. Sharing checks their
    dependencies and Rocq types before joining their identities. *)

Elpi File minks.component lp:{{
  % A variable identifies a slot in this open context. Its current key
  % names the slot and its retired spellings prevent capture.
  pred comp-var i:comp, o:term.
  comp-var (comp _ _ _ _ X _) X.
  pred comp-key i:comp, o:id.
  comp-key (comp _ K _ _ _ _) K.
  pred comp-type i:comp, o:term.
  comp-type (comp _ _ _ _ _ T) T.
  pred comp-spellings i:comp, o:list id.
  comp-spellings (comp _ K H _ _ _) [K | H].

  % Look up written arguments by current key only.
  pred keyed i:list comp, i:id, o:comp.
  keyed Cs K C :- std.mem Cs C, comp-key C K, !.

  pred with-var i:list comp, i:term, o:comp.
  with-var Cs X C :- std.mem Cs C, comp-var C X, !.

  % The components that a term mentions, in context order.
  pred comp-deps i:list comp, i:term, o:list term.
  comp-deps Cs T Xs :-
    std.map-filter Cs (c\x\ comp-var c x, occurs x T) Xs.

  % Two uses of a mixin component depend on the same components. A native
  % field has no component dependencies to compare.
  pred same-dependencies i:list comp, i:option gref, i:term, i:term.
  same-dependencies Cs Head A B :-
    if (Head = some _) (comp-deps Cs A D, comp-deps Cs B D) true.

  % Identity of the dependencies, then Rocq conversion.
  pred compatible i:list comp, i:option gref, i:term, i:term.
  compatible Cs Head A B :- same-dependencies Cs Head A B, coq.unify-eq A B ok.

  % Share component C of Cs with a use of type Ty and identities Added. The
  % use must be compatible with C; the shared component keeps C's variable,
  % type and names and adds the new identities after C's own. The caller
  % chooses C, renames it if needed and replaces it in its context.
  pred share-comp i:list comp, i:comp, i:list identity, i:term, o:comp.
  share-comp Cs (comp Class Key History Head X Old) Added Ty
      (comp Union Key History Head X Old) :-
    compatible Cs Head Old Ty,
    std.filter Added (i\ not (std.mem Class i)) New, std.append Class New Union.

  % Bind the context variables of Cs as products around Tail.
  pred close-comps i:list comp, i:(pred i:comp, o:name), i:term, o:term.
  close-comps [] _ T T.
  close-comps [C | Cs] Name T (prod N Ty Rest) :-
    comp-var C X, comp-type C Ty, Name C N,
    pi y\ sigma cs t\ ((copy X y :- !) => (std.map Cs copy-comp cs, copy T t)),
      close-comps cs Name t (Rest y).

  % Rebind references in the type of a later slot while keeping its own
  % variable available for the next substitution.
  pred copy-comp i:comp, o:comp.
  copy-comp (comp A K H M X T) (comp A K H M X U) :- copy T U.

  pred spelled i:list comp, i:id.
  spelled Cs K :- std.exists Cs (c\ std.mem {comp-spellings c} K).

  % A rename retires the old spelling for the rest of this layout.
  % Reusing it could redirect a later inherited reference.
  pred require-fresh i:list comp, i:id.
  require-fresh Cs K :-
    if (spelled Cs K) (coq.error "Component key is already in use or retired:" K) true.

  % Substitute variables by terms.
  pred subst i:list (pair term term), i:term, o:term.
  subst Env T U :-
    std.map Env (p\c\ sigma x t\ p = pr x t, c = (copy x t :- !)) Hyps,
    Hyps => copy T U.

  % Eliminate applied lambdas, keeping named heads.
  pred beta i:term, o:term.
  beta T U :- (@redflags! coq.redflags.beta => coq.reduction.lazy.norm T U).

  pred add-distinct i:list A, i:list A, o:list A.
  add-distinct Xs Acc Result :-
    std.fold Xs Acc (x\a\b\ if (std.mem a x) (b = a) (b = [x | a])) Result.

  pred meets i:list identity, i:list identity.
  meets A B :- std.exists A (x\ std.mem B x).

  % The component of Cs whose identity class meets Class.
  pred class-comp i:list comp, i:list identity, o:comp.
  class-comp Cs Class C :- std.mem Cs C, C = comp K _ _ _ _ _, meets Class K, !.

  % Whole bases are values. Only the first is an implicit view.
  pred primary-base i:list comp, o:comp.
  primary-base [C | Cs] Base :-
    if (C = comp _ _ _ none _ _) (Base = C) (primary-base Cs Base).

  % Every mixin projection is eligible for typeclass search.
  pred instance-field i:comp.
  instance-field (comp _ _ _ (some Ref) _ _) :- coq.TC.class? Ref.

  % Automatic export assembly uses the first key of each class head.
  pred primary-field i:list comp, i:comp.
  primary-field Cs C :-
    instance-field C, C = comp _ _ _ (some Ref) X _,
    std.filter Cs (c\ c = comp _ _ _ (some Ref) _ _) [comp _ _ _ _ X _ | _].

  % Select a distinct context variable for each stored field of I by
  % identity. Return them in I's constructor order, even after a rename.
  pred map-into i:inductive, i:list comp, o:list term.
  map-into I Cs Xs :-
    field-classes I Rows,
    std.map Rows (r\x\ sigma class c\ field-class r class,
      std.assert! (class-comp Cs class c)
        ("Missing component of " ^ {coq.gref->id (indt I)}),
      comp-var c x) Xs,
    std.fold Xs [] (x\seen\out\ std.assert! (not (std.mem seen x))
      "Two fields of an ancestor select one component", out = [x | seen]) _.

  % Open the constructor fields of record I at the instance Ty as
  % components, introducing one variable per field.
  pred open-fields i:inductive, i:term, i:(list comp -> prop).
  open-fields I Ty K :-
    constructor-fields I Ty Fields, field-classes I Rows,
    open-rows Fields Rows [] K.

  % Specialize the constructor at the record's universe instance before
  % substituting parameters. The remaining products describe stored
  % fields.
  pred constructor-fields i:inductive, i:term, o:term.
  constructor-fields I Ty Fields :-
    coq.safe-dest-app Ty Head Args, coq.env.indt I tt _ _ _ [K] _,
    if (Head = pglobal _ U) (@uinstance! U => coq.env.typeof (indc K) CtorTy)
      (coq.env.typeof (indc K) CtorTy),
    coq.subst-prod Args CtorTy Fields.

  % Pair native types with identities in constructor order. Each field
  % variable is in scope for all later types.
  pred open-rows i:term, i:list (pair gref field-names), i:list comp, i:(list comp -> prop).
  open-rows _ [] Acc K :- K {std.rev Acc}.
  open-rows (prod _ Ty Body) [R | Rows] Acc K :-
    R = pr _ (field-names Key History), field-class R Class,
    mixin-head Ty Head, coq.id->name Key Name,
    @pi-decl Name Ty x\ open-rows (Body x) Rows [comp Class Key History Head x Ty | Acc] K.

  % Open the parameters of record I as variables, then its fields.
  pred generic-context i:inductive, i:(list term -> list comp -> prop).
  generic-context I K :-
    coq.env.typeof (indt I) Arity, coq.env.global (indt I) Head,
    open-parameters Arity Head [] (ps\ty\ open-fields I ty (K ps)).

  % Expose assumptions in declaration order. A local definition
  % contributes its value to later types without consuming an argument.
  pred open-parameters i:term, i:term, i:list term, i:(list term -> term -> prop).
  open-parameters (prod N Ty Body) Head Acc K :- !,
    @pi-decl N Ty x\ open-parameters (Body x) Head [x | Acc] K.
  open-parameters (let _ _ V Body) Head Acc K :- !, open-parameters (Body V) Head Acc K.
  open-parameters _ Head Acc K :- std.rev Acc Ps, coq.mk-app Head Ps Ty, K Ps Ty.
}}.
