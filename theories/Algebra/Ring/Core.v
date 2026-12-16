From Cats Require Export
  Algebra.Ring.Addition.

Local Open Scope algebra_scope.

(** * Semirings and Rings

    Distributivity refers to two specified operations. Absorption
    additionally uses the additive zero. Neither requires a one. *)

(** * 半环与环

    分配律涉及两个指定运算，吸收律还用到加法零元。两者都不需要乘法单位元。 *)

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
  extends Monoid, AddMonoid
  with  hasMagma as hasMul,
        hasUnit as hasOne,
        isDistrib : IsDistributive [baseSet, hasAdd, hasMul],
        isAbsorbing : IsAbsorbing [baseSet, hasAdd, hasMul, hasZero].

Minks.Struct CommSemiring
  extends CommMonoid, Semiring
  with  isCommMagma as isMulComm.

(** A rng uses an additive abelian group. A ring adds a unit for
    the existing multiplication. Fixing the two operations leaves the
    relative interface [IsRingOps]. *)

(** 无幺环采用加法阿贝尔群。环为已有乘法增加单位元。
    固定两个运算后剩下相对接口 [IsRingOps]。 *)

Minks.Struct Rng
  extends Semigroup, AddGroup
  with  hasMagma as hasMul,
        isDistrib : IsDistributive [baseSet, hasAdd, hasMul].

Minks.Struct Ring
  extends Monoid, Rng
  with  hasUnit as hasOne
  exports IsRingOps [hasMul, hasAdd].

Minks.Struct CommRng
  extends CommMagma, Rng
  with  isCommMagma as isMulComm.

Minks.Struct CommRing
  extends CommMonoid, Ring, CommRng.

(** Use the forward projections to infer packed arguments of additive
    notation and laws. Multiplication remains the [HasMagma] default. *)

(** 用正向投影推断加法记号及定律的打包参数。
    乘法仍是默认的 [HasMagma] 实例。 *)

Canonical SemiringToAddMonoid.
Canonical CommSemiringToAddMonoid.
Canonical CommSemiringToSemiring.
Canonical RngToAddMonoid.
Canonical RngToAddGroup.
Canonical RingToAddMonoid.
Canonical RingToAddGroup.
Canonical RingToRng.
Canonical CommRngToAddMonoid.
Canonical CommRngToAddGroup.
Canonical CommRngToRng.
Canonical CommRingToAddMonoid.
Canonical CommRingToAddGroup.
Canonical CommRingToRng.
Canonical CommRingToRing.

(** ** Absorption and Signs

    A distributive multiplication on an additive group annihilates
    zero by cancellation. The same argument identifies the negative
    of a product without a multiplicative unit. *)

(** ** 零的吸收律与符号

    加法群上的分配乘法由消去律得到零的吸收律。
    乘积的相反数也不依赖乘法单位元。 *)

Section Signs.
Context {R : Rng}.

Global Instance Rng_IsAbsorbing
  : IsAbsorbing R (Rng_hasAdd R) (Rng_hasMul R) (Rng_hasZero R).
Proof.
  constructor; intro x.
  - change ((0 : R) ⋅ x ≈S 0). apply (add_cancel_l ((0 : R) ⋅ x)).
    rewrite <- mul_add_r, add_zero_l, add_zero_r. reflexivity.
  - change (x ⋅ 0 ≈S (0 : R)). apply (add_cancel_l (x ⋅ 0)).
    rewrite <- mul_add_l, add_zero_l, add_zero_r. reflexivity.
Qed.

Lemma neg_mul (x y : R) : (- x) ⋅ y ≈S - (x ⋅ y).
Proof.
  apply neg_unique. rewrite <- mul_add_r, add_neg_l, mul_zero_l.
  reflexivity.
Qed.

Lemma mul_neg (x y : R) : x ⋅ (- y) ≈S - (x ⋅ y).
Proof.
  apply neg_unique. rewrite <- mul_add_l, add_neg_l, mul_zero_r.
  reflexivity.
Qed.

Lemma neg_mul_neg (x y : R) : (- x) ⋅ (- y) ≈S x ⋅ y.
Proof. rewrite neg_mul, mul_neg, neg_neg. reflexivity. Qed.

End Signs.

(** Only the proof of absorption is computed. All operations and
    the two units are the ones stored by the ring. *)

(** 只需导出吸收律证明，运算和两个单位元均沿用环中所选者。 *)

Definition RingToSemiring (R : Ring) : Semiring
  := SemiringOfMonoid R (Ring_hasAdd R) (Ring_isAddAssoc R)
       (Ring_hasZero R) (Ring_isAddComm R) (Ring_isDistrib R)
       (Rng_IsAbsorbing (R := R)).

Definition CommRingToCommSemiring (R : CommRing) : CommSemiring
  := CommSemiringOfSemiring (RingToSemiring R) (CommRing_isMulComm R).
