From Cats.Order Require Export Complete.
From Cats.Order Require Import Predicate.

#[local]
Open Scope order_scope.

(** * Upper and Lower Sets

    Membership in an upper set travels along a relation.
    Neither reflexivity nor transitivity is needed to take
    intersections and unions. *)

(** * 上闭集与下闭集

    上闭集的隶属见证沿关系传递。
    对上闭集取交和并都不需要自反性或传递性。 *)

Section UpperPredicates.
Context {X : Type} (R : X → X → Type).

Definition is_upper (U : X → Type)
  := ∀ x y, R x y → U x → U y.

Definition upper_ext {U V : X → Type}
    (E : ∀ x, U x ↔ V x) (h : is_upper U)
  : is_upper V
  := λ x y p v, fst (E y) (h x y p (snd (E x) v)).

Definition upper_const (A : Type)
  : is_upper (λ _, A)
  := λ _ _ _ a, a.

Definition upper_inter {U V : X → Type}
    (h : is_upper U) (k : is_upper V)
  : is_upper (λ x, U x ∧ V x)
  := λ x y p w, (h x y p (fst w), k x y p (snd w)).

Definition upper_intersection {I : Type} (U : I → X → Type)
    (h : ∀ i, is_upper (U i))
  : is_upper (λ x, ∀ i, U i x)
  := λ x y p u i, h i x y p (u i).

Definition upper_union {I : Type} (U : I → X → Type)
    (h : ∀ i, is_upper (U i))
  : is_upper (λ x, ∃ i, U i x).
Proof. intros x y p [i u]. exists i. exact (h i x y p u). Defined.

End UpperPredicates.

(** ** Upper Sets of a Preorder

    The comparison induced by equality suffices to transport
    membership. A principal upper set is the least upper set
    containing its generator. *)

(** ** 预序上的上闭集

    由相等诱导的比较足以传递隶属见证。
    主上集是包含其生成元的最小上闭集。 *)

Minks.Mixin IsUpper (P : Preorder) (U : P → Type)
  :=
  { upper_closed : is_upper (@leq P _) U
  }.

Minks.Struct UpperSet@{u e r m +} (P : Preorder@{u e r})
  over  upperMember : (P → Type@{m})
  with  isUpper : IsUpper [P, upperMember].

#[global]
Instance upper_proper {P : Preorder} (U : P → Type)
    `{!IsUpper P U}
  : Proper ([≈S] ==> iffT) U.
Proof.
  intros x y E. split.
  - apply (upper_closed x y). exact (leq_of_equiv x y E).
  - apply (upper_closed y x). apply leq_of_equiv. symmetry. exact E.
Defined.

Definition PrincipalUpper {P : Preorder} (x : P)
  : UpperSet P
  := MakeUpperSet P (λ y, x ≤ y)
    {|upper_closed y z p q := leq_trans x y z q p|}.

Definition PrincipalUpper_leq {P : Preorder} (x : P)
    (U : UpperSet P)
  : entails P (PrincipalUpper x) U ↔ U x.
Proof.
  split.
  - intro h. exact (h x (reflexivity x)).
  - intros u y p. exact (upper_closed x y p u).
Defined.

(** ** The Complete Lattice of Upper Sets

    Order predicates by entailment, ignoring closure witnesses.
    The bounds of the predicate lattice restrict to upper sets
    since pointwise intersections and unions remain upper. *)

(** ** 上闭集的完备格

    按蕴含排序谓词，不比较上闭性的见证。
    逐点交与并保持上闭性，因此谓词格中的界可限制到上闭集。 *)

Section UpperBounds.
Universes u e r m.
Context (P : Preorder@{u e r}).
Let U := UpperSet@{u e r m} P.

Definition UpperSetPoset
  : Poset.
Proof.
  refine (@PosetOfRelation U (λ A B, entails P A B) _).
  split.
  - exact (λ _ x a, a).
  - exact (λ _ _ _ f g x a, g x (f x a)).
Defined.

Definition UpperSetPoset_HasAMeet
  : HasAMeet@{_ _ _ m} UpperSetPoset.
Proof.
  refine
    {|ameet (I : Type@{m}) (F : I → U) :=
        MakeUpperSet P (λ x, ∀ i, F i x)
          {|upper_closed :=
              upper_intersection _ (λ i, F i) (λ i, upper_closed)
          |}
    ; ameet_universal := _
    |}.
  intros I F.
  pose (H := @ameet_universal _ _ (PredicatePoset_HasAMeet P)
    I (λ i, F i)).
  split; [exact (fst H) | intro Z; exact (snd H Z)].
Defined.

Definition UpperSetPoset_HasAJoin
  : HasAJoin@{_ _ _ m} UpperSetPoset.
Proof.
  refine (AJoinOfUniversal (S := UpperSetPoset)
    (λ I F, MakeUpperSet P (λ x, ∃ i, F i x)
      {|upper_closed := upper_union _ (λ i, F i)
          (λ i, upper_closed)
      |}) _).
  intros I F.
  pose (H := @ajoin_universal _ _ (PredicatePoset_HasAJoin P)
    I (λ i, F i)).
  split; [exact (fst H) | intro Z; exact (snd H Z)].
Defined.

Definition UpperSetLattice
  : CompleteLattice
  := CompleteLatticeOfHasCompleteLattice UpperSetPoset
    (MakeHasCompleteLattice UpperSetPoset
      UpperSetPoset_HasAMeet UpperSetPoset_HasAJoin).

End UpperBounds.

(** ** Lower Sets

    Reverse the order on points. Inclusion still orders the
    resulting lower sets, so intersections remain meets and
    unions remain joins. *)

(** ** 下闭集

    只反转点之间的序。下闭集仍按包含关系排序，
    因而交仍是下确界，并仍是上确界。 *)

Definition is_lower {X : Type} (R : X → X → Type)
  : (X → Type) → Type
  := is_upper (λ x y, R y x).

Definition LowerSet (P : Preorder)
  := UpperSet P^od.

Definition lower_closed {P : Preorder} (U : LowerSet P)
  : is_lower (@leq P _) U
  := @upper_closed P^od U _.

Definition PrincipalLower {P : Preorder} (x : P)
  : LowerSet P
  := PrincipalUpper (P := P^od) x.

Definition PrincipalLower_leq {P : Preorder} (x : P)
    (U : LowerSet P)
  : entails P (PrincipalLower x) U ↔ U x
  := PrincipalUpper_leq (P := P^od) x U.

Definition LowerSetLattice@{u e r m +} (P : Preorder@{u e r})
  : CompleteLattice@{_ _ _ m}
  := UpperSetLattice P^od.
