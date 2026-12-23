From Stdlib Require Import Arith.PeanoNat.
From Cats Require Export
  Data.Nat.Core
  Data.Nat.Order
  Order.Lattice.

(** * The Natural Number Poset

    Keep the equality of [NatS] and the computational comparisons of
    [NatLe]. Arithmetic antisymmetry identifies mutually comparable
    representatives. *)

(** * 自然数偏序

    保留 [NatS] 的相等和 [NatLe] 的可计算比较。算术的反对称性将双向
    可比的代表识别为相等。 *)

Program Definition NatPoset : Poset
  := MakePoset NatS {|leq := NatLe|}
       {|leq_of_equiv _ _ := _
       ; leq_trans _ _ _ := nat_le_trans
       |}
       {|leq_antisym _ _ := _|}.
Next Obligation. subst. apply nat_le_refl. Defined.
Next Obligation.
  apply Nat.le_antisymm; apply nat_le_to_le; assumption.
Qed.

(** Successor carries the supplied comparison unchanged. *)

(** 后继映射原样传递给定的比较见证。 *)

Definition succ_monotone : is_monotone NatPoset NatPoset S
  := λ x y h, h.

(** * Minimum and Maximum

    Use the arithmetic bounds to build computational comparisons.
    The chosen operations reduce to [Nat.min] and [Nat.max]. *)

(** * 最小值与最大值

    由算术界构造可计算的比较。选定的运算归约为 [Nat.min] 和 [Nat.max]。 *)

Definition NatPoset_HasMeet : HasMeet NatPoset.
Proof.
  refine {|meet (x y : NatPoset) := Nat.min x y; meet_universal := _|}.
  intros x y. split.
  - split; apply nat_le_of_le; [apply Nat.le_min_l | apply Nat.le_min_r].
  - intros z h k. apply nat_le_of_le, Nat.min_glb;
      apply nat_le_to_le; assumption.
Defined.

Definition NatPoset_HasJoin : HasJoin NatPoset.
Proof.
  refine (JoinOfUniversal (S := NatPoset) Nat.max _).
  intros x y. split.
  - split; apply nat_le_of_le; [apply Nat.le_max_l | apply Nat.le_max_r].
  - intros z h k. apply nat_le_of_le, Nat.max_lub;
      apply nat_le_to_le; assumption.
Defined.

Definition NatLattice : Lattice
  := LatticeOfHasLattice NatPoset
       (MakeHasLattice NatPoset NatPoset_HasMeet NatPoset_HasJoin).

(** Zero is least and minimum distributes over maximum. *)

(** 零为最小元，最小值对最大值满足分配律。 *)

Definition NatLatticeWithBottom : LatticeWithBottom
  := LatticeWithBottomOfLattice NatLattice
       (BottomOfLeast (S := NatLattice) 0 (λ _, tt)).

Definition NatDistributiveLattice : DistributiveLattice.
Proof.
  refine (DistributiveLatticeOfLattice NatLattice _).
  constructor. exact Nat.min_max_distr.
Defined.
