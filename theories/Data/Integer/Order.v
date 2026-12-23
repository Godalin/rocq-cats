From Stdlib Require Import
  ZArith.ZArith
  Lia.
From Cats Require Export
  Order.PositiveCone.

#[local]
Open Scope Z_scope.
#[local]
Open Scope order_scope.

(** * Ordering the Additive Group of Integers

    The nonnegative cone is the image of the natural numbers.
    A comparison remembers the natural distance between its
    endpoints, including when the interval crosses zero. *)

(** * 整数加法群上的序

    非负锥是自然数的像。比较见证保留两个端点之间的自然数距离，
    即使区间跨过零点也一样。 *)

#[program]
Definition IntegerS
  : SetC
  := MakeSetC Z {|set_equiv := @eq Z|}.

#[program]
Definition IntegerAddition
  : AbGroup
  := MakeAbGroup IntegerS
    {|bop := Z.add|}
    {|assoc := _|}
    {|bop_unit := 0
    ; isUnit :=
      {|unit_l := Z.add_0_l
      ; unit_r := Z.add_0_r
      |}
    |}
    {|inv := Z.opp
    ; isInv :=
      {|inv_l := Z.add_opp_diag_l
      ; inv_r := Z.add_opp_diag_r
      |}
    |}
    {|comm := Z.add_comm|}.
Next Obligation. symmetry. apply Z.add_assoc. Qed.

(** Membership transports the same natural number along equality.
    Addition sums the numbers before checking the equation. *)

(** 沿相等搬运隶属见证时保留同一个自然数。相加时先计算自然数的和，
    再验证等式。 *)

Definition nat_image (z : Z)
  := ∃ n : nat, Z.of_nat n = z.

#[global]
Instance nat_image_IsPositiveCone
  : IsPositiveCone IntegerAddition nat_image.
Proof.
  constructor.
  - intros x y E. split; intro h; exists h.1.
    + exact (eq_trans h.2 E).
    + exact (eq_trans h.2 (eq_sym E)).
  - exists O. reflexivity.
  - intros x y h k. exists (h.1 + k.1)%nat.
    abstract (rewrite Nat2Z.inj_add, h.2, k.2; reflexivity).
  - abstract (intros x [n h] [m k];
      change (Z.of_nat m = - x) in k; change (x = 0); lia).
Defined.

Definition IntegerCone
  : PositiveCone IntegerAddition
  := MakePositiveCone IntegerAddition nat_image _.

Definition IntegerOrder
  : OrderedAbGroup
  := OrderedAbGroupOfCone IntegerCone.

(** Recover the usual comparison. Going back takes the natural
    part of the difference independently of the inequality proof. *)

(** 恢复通常的整数比较。反向构造取差的自然数部分，
    计算不依赖不等式的证明。 *)

Definition integer_le_iff (x y : Z)
  : x ≤[IntegerOrder] y ↔ (x <= y)%Z.
Proof.
  change (nat_image (- x + y) ↔ (x <= y)%Z).
  split.
  - abstract (intros [n E]; lia).
  - intro h. exists (Z.to_nat (y - x)). abstract lia.
Defined.
