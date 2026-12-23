From Stdlib Require Import
  Arith.PeanoNat
  PArith.BinPos
  PArith.Pnat
  Lia.
From Cats Require Export
  Instance.Nat.Semiring
  Order.Divisibility.
From Cats Require Import
  Instance.Nat.Order
  Instance.Set.Nat.

(** * Two Arithmetic Orders

    With addition, a factor is a difference. With multiplication
    on positive numbers, it is a quotient. In both cases the
    witness can be calculated independently of its proof. *)

(** * 两种算术序

    加法的因子是差，正数乘法的因子是商。
    两种情形下见证都可以独立于证明计算。 *)

Definition nat_add_divides (n m : nat)
  : @divides NatAddition n m ↔ NatLe n m.
Proof.
  split.
  - intros [d E]. apply nat_le_of_le.
    change (n + d = m)%nat in E. lia.
  - intro H. exists (m - n)%nat.
    change (n + (m - n) = m)%nat.
    rewrite Nat.add_comm. apply Nat.sub_add. exact (nat_le_to_le H).
Defined.

#[global]
Instance NatAddition_IsPoset
  : IsPoset (DivisibilityPreorder NatAddition).
Proof.
  constructor. intros n m h k. apply Nat.le_antisymm.
  - exact (nat_le_to_le (fst (nat_add_divides n m) h)).
  - exact (nat_le_to_le (fst (nat_add_divides m n) k)).
Qed.

(** ** Positive Multiplication

    Native equality of positive numbers is the specified
    equality. Cancellation and the factors of one give
    antisymmetry by the general criterion. *)

(** ** 正数乘法

    正整数采用原生相等。由消去律与一的因子性质，
    通过一般判据得到反对称性。 *)

#[program]
Definition PositiveS
  : SetC
  := MakeSetC positive {|set_equiv := @eq positive|}.

#[program]
Definition PositiveMultiplication
  : CommMonoid
  := MakeCommMonoid PositiveS
    {|bop := Pos.mul|}
    {|assoc := _|}
    {|bop_unit := 1%positive
    ; isUnit :=
      {|unit_l := Pos.mul_1_l
      ; unit_r := Pos.mul_1_r
      |}
    |}
    {|comm := Pos.mul_comm|}.
Next Obligation. symmetry. apply Pos.mul_assoc. Qed.

#[global]
Instance PositiveMultiplication_IsPoset
  : IsPoset (DivisibilityPreorder PositiveMultiplication)
  := snd (divides_antisym_cancel PositiveMultiplication
       (λ x a b, proj1 (Pos.mul_cancel_l a b x))) Pos.mul_eq_1_l.

Definition PositiveDivisibility
  : Poset
  := PosetOfPreorder (DivisibilityPreorder PositiveMultiplication) _.

(** Compute a quotient first. The propositional witness of
    divisibility is used only to justify its equation. *)

(** 先计算商。命题中的整除见证只用于证明商满足相应等式。 *)

Definition positive_divides (x y : positive)
  : @divides PositiveMultiplication x y ↔ Pos.divide x y.
Proof.
  split.
  - intros [d E]. exists d.
    rewrite Pos.mul_comm. symmetry. exact E.
  - intro H. exists (Pos.of_nat (Pos.to_nat y / Pos.to_nat x)).
    change (x * Pos.of_nat (Pos.to_nat y / Pos.to_nat x) = y)%positive.
    destruct H as [d ->].
    rewrite Pos2Nat.inj_mul, Nat.div_mul, Pos2Nat.id.
    + apply Pos.mul_comm.
    + pose proof (Pos2Nat.is_pos x). lia.
Defined.
