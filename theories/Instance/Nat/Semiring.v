From Stdlib Require Import
  Arith.PeanoNat.
From Cats Require Import
  Algebra.Ring.Core
  Instance.Set.Nat.

(** * The Natural Number Semiring

    Addition and multiplication share [NatS]. The zero laws are
    arithmetic facts here, as additive cancellation by negatives
    is unavailable. *)

(** * 自然数半环

    加法和乘法共享 [NatS]。自然数没有加法逆元，
    零的吸收律直接取自算术。 *)

Program Definition NatAddition : CommMonoid
  := MakeCommMonoid NatS
    {|bop := Nat.add|}
    {|assoc := _|}
    {|bop_unit := 0%nat
    ; isUnit :=
        {|unit_l := Nat.add_0_l
        ; unit_r := Nat.add_0_r
        |}
    |}
    {|comm := Nat.add_comm|}.
Next Obligation. symmetry. apply Nat.add_assoc. Qed.

Program Definition NatMultiplication : Monoid
  := MakeMonoid NatS
    {|bop := Nat.mul|}
    {|assoc := _|}
    {|bop_unit := 1%nat
    ; isUnit :=
        {|unit_l := Nat.mul_1_l
        ; unit_r := Nat.mul_1_r
        |}
    |}.
Next Obligation. symmetry. apply Nat.mul_assoc. Qed.

(** The two monoids determine the selected semiring operations. *)

(** 两个幺半群确定选定的半环运算。 *)

Program Definition NatSemiring : Semiring
  := SemiringOfMonoid NatMultiplication
    (CommMonoid_hasMagma NatAddition)
    (CommMonoid_isSemigroup NatAddition)
    (CommMonoid_hasUnit NatAddition)
    (CommMonoid_isCommMagma NatAddition)
    {|mul_add_l := Nat.mul_add_distr_l
    ; mul_add_r := Nat.mul_add_distr_r
    |}
    {|mul_zero_l := Nat.mul_0_l
    ; mul_zero_r := Nat.mul_0_r
    |}.

Program Definition NatCommSemiring : CommSemiring
  := CommSemiringOfSemiring NatSemiring {|comm := Nat.mul_comm|}.
