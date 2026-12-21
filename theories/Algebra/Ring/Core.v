From Cats Require Export
  Algebra.Group.Abelian.
From Cats Require Import
  Algebra.Group.Equation.

(** * Semirings and Rings

    Distributivity refers to two specified operations. Absorption
    additionally uses the additive zero. Neither requires a one. *)

(** * 半环与环

    分配律涉及两个指定运算，吸收律还用到加法零元。
    两者都不需要乘法单位元。 *)

Section Operations.
Context (S : SetC) (A M : HasMagma S).
Let plus := @mul S A.
Let times := @mul S M.

Minks.Mixin IsDistributive
  :=
  { mul_add_l (x y z : S)
    : times x (plus y z) ≈S plus (times x y) (times x z)
  ; mul_add_r (x y z : S)
    : times (plus x y) z ≈S plus (times x z) (times y z)
  }.

Context (Z : @HasUnit S A).
Let zero := @mul_unit S A Z.

Minks.Mixin IsAbsorbing
  :=
  { mul_zero_l (x : S) : times zero x ≈S zero
  ; mul_zero_r (x : S) : times x zero ≈S zero
  }.

End Operations.

Arguments mul_add_l {_ _ _ _} _ _ _.
Arguments mul_add_r {_ _ _ _} _ _ _.
Arguments mul_zero_l {_ _ _ _ _} _.
Arguments mul_zero_r {_ _ _ _ _} _.

(** The multiplicative monoid and the additive commutative monoid
    share the base set. The keys for their operations stay distinct. *)

(** 乘法幺半群和加法交换幺半群共享底层广集，运算的键保持独立。 *)

Minks.Struct Semiring
  extends Monoid
  with  hasMagma as hasMul,
        hasUnit as hasOne,
        [hasAdd, isAddAssoc, hasZero, isAddComm]
        : HasCommMonoid [baseSet],
        isDistrib
        : IsDistributive [baseSet, hasAdd, hasMul],
        isAbsorbing
        : IsAbsorbing [baseSet, hasAdd, hasMul, hasZero].

Minks.Struct CommSemiring
  extends CommMonoid, Semiring
  with  isCommMagma as isMulComm.

(** A rng reuses the additive laws and distributivity of a semiring.
    The zero determines the operation inverted by [hasNeg].
    A ring adds a multiplicative unit. Fixing the two operations
    leaves the relative interface [IsRingOps]. *)

(** 无幺环复用半环的加法定律与分配律。零元确定 [hasNeg]
    所对应的运算。环再加入乘法单位元。固定两个运算后，
    剩下相对接口 [IsRingOps]。 *)

Minks.Struct Rng
  extends Semigroup
  with  hasMagma as hasMul,
        isAddAssoc, hasZero, hasNeg : HasInv,
        isAddComm, isDistrib.

Minks.Struct Ring
  extends Monoid, Rng
  with  hasUnit as hasOne
  exports IsRingOps [hasMul, hasAdd].

Minks.Struct CommRng
  extends CommMagma, Rng
  with  isCommMagma as isMulComm.

Minks.Struct CommRing
  extends CommMonoid, Ring, CommRng.

(** ** Ring Notation

    [RingOps] selects addition, multiplication and zero on one
    setoid. Rewriting selects the laws of that same addition.
    [1] uses the unit stored by [Semiring].
    Negation uses the inverse stored by [Rng], even when another
    abelian group is available on the same setoid. *)

(** ** 环记号

    [RingOps] 在同一广集上选取加法、乘法和零元。
    重写时取这份加法对应的定律。
    [1] 取自 [Semiring] 的乘法单位元。即使同一广集上还有其他阿贝尔群，
    负号也取 [Rng] 选定的加法逆元。 *)

Minks.Struct RingOps
  with  hasAdd, hasMul, hasZero.

Declare Scope ring_scope.
Delimit Scope ring_scope with ring.
#[local]
Open Scope ring_scope.

Infix "⋅"
  := (@mul _ (RingOps_hasMul _))
  (at level 40, left associativity)
  : ring_scope.

Notation "1"
  := (@mul_unit _ _ (Semiring_hasOne _))
  : ring_scope.

Infix "+"
  := (@mul _ (RingOps_hasAdd _))
  (at level 50, left associativity)
  : ring_scope.

Notation "0"
  := (@mul_unit _ _ (RingOps_hasZero _))
  : ring_scope.

Abbreviation add_assoc
  := (mul_assoc (hasMagma := RingOps_hasAdd _)).
Abbreviation add_comm
  := (mul_comm (hasMagma := RingOps_hasAdd _)).
Abbreviation add_zero_l
  := (@mul_unit_l _ _ _ (isUnit (HasUnit := RingOps_hasZero _))).
Abbreviation add_zero_r
  := (@mul_unit_r _ _ _ (isUnit (HasUnit := RingOps_hasZero _))).

Notation "- x"
  := (@inv _ _ _ (Rng_hasNeg _) x)
  (at level 35)
  : ring_scope.

(** ** Absorption and Signs

    A distributive multiplication on an additive group annihilates
    zero by cancellation. The same argument identifies the negative
    of a product without a multiplicative unit. *)

(** ** 零的吸收律与符号

    加法群上的分配乘法由消去律得到零的吸收律。
    乘积的相反数也不依赖乘法单位元。 *)

Section Signs.
Context {R : Rng}.

(** Select addition on [R] locally. The inverse and cancellation
    laws infer a [Group] directly from the type of an element. *)

(** 在本节中为 [R] 选取加法。逆元律和消去律直接从元素的类型
    推断 [Group]。 *)

Let additive := AbGroupOfHasAbGroup R.
#[local]
Canonical additive.

Let additive_group := MakeGroup R _ _ _ _.
#[local]
Canonical additive_group.

Definition add_neg_l (x : R)
  : - x + x ≈S 0
  := mul_inv_l x.

Definition add_neg_r (x : R)
  : x + - x ≈S 0
  := mul_inv_r x.

Definition neg_neg (x : R)
  : - (- x) ≈S x
  := inv_inv x.

Definition neg_unique (x y : R)
  : y + x ≈S 0 → y ≈S - x
  := inv_unique x y.

Definition add_cancel_l (x y z : R)
  : x + y ≈S x + z → y ≈S z
  := mul_cancel_l x y z.

#[global]
Instance Rng_IsAbsorbing
  : IsAbsorbing R
      (Rng_hasAdd R)
      (Rng_hasMul R)
      (Rng_hasZero R).
Proof.
  constructor; intro x.
  - apply (add_cancel_l (0 ⋅ x)).
    rewrite <- mul_add_r, add_zero_l, add_zero_r.
    reflexivity.
  - apply (add_cancel_l (x ⋅ 0)).
    rewrite <- mul_add_l, add_zero_l, add_zero_r.
    reflexivity.
Qed.

Lemma neg_mul (x y : R)
  : (- x) ⋅ y ≈S - (x ⋅ y).
Proof.
  apply neg_unique.
  rewrite <- mul_add_r, add_neg_l, mul_zero_l.
  reflexivity.
Qed.

Lemma mul_neg (x y : R)
  : x ⋅ (- y) ≈S - (x ⋅ y).
Proof.
  apply neg_unique.
  rewrite <- mul_add_l, add_neg_l, mul_zero_r.
  reflexivity.
Qed.

Lemma neg_mul_neg (x y : R)
  : (- x) ⋅ (- y) ≈S x ⋅ y.
Proof.
  rewrite neg_mul, mul_neg, neg_neg.
  reflexivity.
Qed.

End Signs.
