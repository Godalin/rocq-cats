From Cats.Order Require Export Frame.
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

Definition PrincipalUpper@{u e r m} {P : Preorder@{u e r}} (x : P)
  : UpperSet@{u e r m} P
  := MakeUpperSet@{u e r m} P (λ y, x ≤ y)
    {|upper_closed y z p q := leq_trans x y z q p|}.

Definition PrincipalUpper_leq {P : Preorder} (x : P)
    (U : UpperSet P)
  : entails P (PrincipalUpper x) U ↔ U x.
Proof.
  split.
  - intro h. exact (h x (reflexivity x)).
  - intros u y p. exact (upper_closed x y p u).
Defined.

(** ** The Frame and Complete Lattice of Upper Sets

    Order predicates by entailment, ignoring closure witnesses.
    Binary intersections and small unions give a frame.
    All small intersections are upper too, so the same
    joins also yield a complete lattice. *)

(** ** 上闭集的框架与完备格

    按蕴含排序谓词，不比较上闭性的见证。
    二元交与小指标并给出框架。小指标交仍是上闭集，
    因而同一份并运算也给出完备格。 *)

Section UpperBounds.
Universes u e r m.
Context (P : Preorder@{u e r}).

Definition UpperSetFrame
  : Frame@{_ _ _ m}
  := FrameOfPredicates (UpperSet_upperMember@{u e r m} P)
    (λ I F, MakeUpperSet P (λ x, ∃ i, F i x)
      {|upper_closed := upper_union _ (λ i, F i)
          (λ i, upper_closed)
      |})
    (λ _ _ _, reflexivity _)
    (λ A B, MakeUpperSet P (λ x, A x ∧ B x)
      {|upper_closed := upper_inter _ upper_closed upper_closed|})
    (λ _ _ _, reflexivity _)
    (MakeUpperSet P (λ _, unit) {|upper_closed := upper_const _ unit|})
    (λ _, tt).

Definition UpperSetPoset
  : Poset
  := FrameToPoset UpperSetFrame.

Definition UpperSetPoset_HasAMeet
  : HasAMeet@{_ _ _ m} UpperSetPoset.
Proof.
  refine
    {|ameet (I : Type@{m}) (F : I → UpperSet@{u e r m} P) :=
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
  : HasAJoin@{_ _ _ m} UpperSetPoset
  := Frame_hasAJoin UpperSetFrame.

Definition UpperSetLattice
  : CompleteLattice
  := CompleteLatticeOfHasCompleteLattice UpperSetPoset
    (MakeHasCompleteLattice UpperSetPoset
      UpperSetPoset_HasAMeet UpperSetPoset_HasAJoin).

End UpperBounds.

(** ** Principal Generators

    When the members of [U] can index a join, their principal
    upper sets generate [U]. A principal upper set is already
    contained in one summand whenever it is contained in a union. *)

(** ** 主上集生成

    当 [U] 中的元素可作为并的指标时，它们的主上集生成 [U]。
    若主上集包含于一族上闭集的并，则它已包含于其中某一项。 *)

Section PrincipalGenerators.
Universes u e r m.
Context {P : Preorder@{u e r}}.
Let L : Frame@{_ _ _ m} := UpperSetFrame P.

Definition PrincipalUpper_leq_ajoin (x : P)
    {I : Type@{m}} (F : I → L)
  : PrincipalUpper x ≤[L] ajoin F
    ↔ ∃ i, PrincipalUpper x ≤[L] F i.
Proof.
  split.
  - intro h. destruct (h x (reflexivity x)) as [i v].
    exists i. exact (snd (PrincipalUpper_leq x (F i)) v).
  - intros [i h] y p. exists i. exact (h y p).
Defined.

Definition upper_principal_join (U : L)
  : U ≈S ajoin (S := L) (λ a : (∃ x, U x), PrincipalUpper a.1).
Proof.
  split.
  - intros x h. exists (x; h). exact (reflexivity x).
  - intros y [[x h] p]. exact (upper_closed x y p h).
Defined.

End PrincipalGenerators.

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

Definition PrincipalLower@{u e r m} {P : Preorder@{u e r}} (x : P)
  : LowerSet@{u e r m} P
  := PrincipalUpper (P := P^od) x.

Definition PrincipalLower_leq {P : Preorder} (x : P)
    (U : LowerSet P)
  : entails P (PrincipalLower x) U ↔ U x
  := PrincipalUpper_leq (P := P^od) x U.

Definition LowerSetLattice@{u e r m +} (P : Preorder@{u e r})
  : CompleteLattice@{_ _ _ m}
  := UpperSetLattice P^od.

Definition LowerSetFrame@{u e r m +} (P : Preorder@{u e r})
  : Frame@{_ _ _ m}
  := UpperSetFrame P^od.

(** The dual generators are principal lower sets. Inclusion
    still compares the predicates in the same direction. *)

(** 对偶的生成元是主下集，谓词的包含方向保持不变。 *)

Section LowerGenerators.
Universes u e r m.
Context {P : Preorder@{u e r}}.
Let L : Frame@{_ _ _ m} := LowerSetFrame P.

Definition PrincipalLower_leq_ajoin (x : P)
    {I : Type@{m}} (F : I → L)
  : PrincipalLower x ≤[L] ajoin F
    ↔ ∃ i, PrincipalLower x ≤[L] F i
  := PrincipalUpper_leq_ajoin (P := P^od) x F.

Definition lower_principal_join (U : L)
  : U ≈S ajoin (S := L) (λ a : (∃ x : P, U x), PrincipalLower a.1)
  := upper_principal_join (P := P^od) U.

End LowerGenerators.
