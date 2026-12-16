From Cats Require Import
  Order.Heyting
  Instance.Bool.Group.

Local Open Scope order_scope.

(** * The Two-Element Boolean Algebra

    Use the same set as the xor group. The order has one impossible
    comparison, from true to false. *)

(** * 二元布尔代数

    沿用异或群的集合。序中唯一不可能的比较是从真到假。 *)

Definition bool_le (x y : bool) : Type
  := match x, y with
     | true, false => Empty_set
     | _, _ => unit
     end.

Definition BoolPoset : Poset.
Proof.
  unshelve refine (MakePoset BoolS
    {|leq (x y : BoolS) := bool_le x y|} _ _).
  - constructor.
    + intros x y E. destruct E, x; exact tt.
    + intros [|] [|] [|] h k; solve [exact tt | destruct h | destruct k].
  - constructor. intros [|] [|] h k;
      solve [reflexivity | destruct h | destruct k].
Defined.

(** Conjunction and disjunction are the two binary bounds. *)

(** 合取和析取给出两个二元界。 *)

Definition BoolPoset_HasMeet : HasMeet BoolPoset.
Proof.
  refine {|meet (x y : BoolPoset) := andb x y; meet_universal := _|}.
  intros [|] [|]; split; try (split; exact tt).
  all: intros [|] h k; solve [exact tt | destruct h | destruct k].
Defined.

Definition BoolPoset_HasJoin : HasJoin BoolPoset.
Proof.
  refine (JoinOfUniversal (S := BoolPoset) orb _).
  intros [|] [|]; split; try (split; exact tt).
  all: intros [|] h k; solve [exact tt | destruct h | destruct k].
Defined.

Definition BoolLattice : Lattice
  := LatticeOfHasLattice BoolPoset
       (MakeHasLattice BoolPoset BoolPoset_HasMeet BoolPoset_HasJoin).

Definition BoolBounds : BoundedLattice.
Proof.
  unshelve refine (BoundedLatticeOfLatticeWithTop
    (LatticeWithTopOfLattice BoolLattice
      {|top := (true : BoolLattice); leq_top := _|})
    (BottomOfLeast (S := BoolLattice) false _)).
  all: intros [|]; exact tt.
Defined.

(** Material implication is right adjoint to conjunction, and its
    specialization at false is involutive. *)

(** 实质蕴含是合取的右伴随，其在假处的特化是对合。 *)

Definition BoolHeyting : HeytingAlgebra.
Proof.
  refine (HeytingAlgebraOfBoundedLattice BoolBounds
    {|imply (x y : BoolBounds) := orb (negb x) y
    ; imply_universal := _
    |}).
  intros [|] [|] [|]; split; intro h; solve [exact tt | destruct h].
Defined.

Definition BoolAlgebra : BooleanAlgebra.
Proof.
  refine (BooleanAlgebraOfHeytingAlgebra BoolHeyting
    {|double_negation := _|}).
  intros [|]; reflexivity.
Defined.
