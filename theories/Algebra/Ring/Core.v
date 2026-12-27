From Cats Require Export
  Algebra.Group.Abelian
  Algebra.Group.Equation.

(** * Semirings and Rings

    Distributivity refers to two specified operations. Absorption
    additionally uses the additive zero. Neither requires a one. *)

(** * 半环与环

    分配律涉及两个指定运算，吸收律还用到加法零元。
    两者都不需要乘法单位元。 *)

Section Operations.
Context (S : SetC) (A M : HasMagma S).
Let plus := @bop S A.
Let times := @bop S M.

Minks.Mixin IsDistributive
  :=
  { mul_add_l (x y z : S)
    : times x (plus y z) ≈S plus (times x y) (times x z)
  ; mul_add_r (x y z : S)
    : times (plus x y) z ≈S plus (times x z) (times y z)
  }.

Context (Z : @HasUnit S A).
Let zero := @bop_unit S A Z.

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

(** The parents share the same rng. The ring supplies the unit
    and the commutative rng supplies commutativity of multiplication. *)

(** 两个父结构共享同一个无幺环。环提供乘法单位元，
    交换无幺环提供乘法交换律。 *)

Minks.Struct CommRing
  extends Ring, CommRng.

(** ** Ring Notation and Laws

    [RingOps] selects addition, multiplication and zero on one
    setoid. In a commutative ring, [rewrite comm] exchanges the
    summands of [x ⋅ y + z]. Use [rewrite (comm x y)] to exchange
    the factors instead.
    [1] uses the unit stored by [Semiring].
    Negation uses the inverse stored by [Rng], even when another
    abelian group is available on the same setoid. *)

(** ** 环记号与定律

    [RingOps] 在同一广集上选取加法、乘法和零元。
    在交换环中，[rewrite comm] 交换 [x ⋅ y + z] 的两个加数。
    若要交换乘积的因子，可用 [rewrite (comm x y)]。
    [1] 取自 [Semiring] 的乘法单位元。即使同一广集上还有其他阿贝尔群，
    负号也取 [Rng] 选定的加法逆元。 *)

Minks.Struct RingOps
  with  hasMul, hasZero.

Declare Scope ring_scope.
Delimit Scope ring_scope with ring.
#[local]
Open Scope ring_scope.

Infix "⋅"
  := (@bop _ (RingOps_hasMul _))
  (at level 40, left associativity)
  : ring_scope.

Notation "1"
  := (@bop_unit _ _ (Semiring_hasOne _))
  : ring_scope.

Infix "+"
  := (@bop _ (RingOps_hasAdd _))
  (at level 50, left associativity)
  : ring_scope.

Notation "0"
  := (@bop_unit _ _ (RingOps_hasZero _))
  : ring_scope.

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

#[global]
Instance Rng_IsAbsorbing
  : IsAbsorbing R
      (Rng_hasAdd R)
      (Rng_hasMul R)
      (Rng_hasZero R).
Proof.
  constructor; intro x.
  - apply (cancel_l (0 ⋅ x)).
    rewrite <- mul_add_r, unit_l, unit_r.
    reflexivity.
  - apply (cancel_l (x ⋅ 0)).
    rewrite <- mul_add_l, unit_l, unit_r.
    reflexivity.
Qed.

Lemma neg_mul (x y : R)
  : (- x) ⋅ y ≈S - (x ⋅ y).
Proof.
  apply inv_unique.
  rewrite <- mul_add_r, inv_l, mul_zero_l.
  reflexivity.
Qed.

Lemma mul_neg (x y : R)
  : x ⋅ (- y) ≈S - (x ⋅ y).
Proof.
  apply inv_unique.
  rewrite <- mul_add_l, inv_l, mul_zero_r.
  reflexivity.
Qed.

Lemma neg_mul_neg (x y : R)
  : (- x) ⋅ (- y) ≈S x ⋅ y.
Proof.
  rewrite neg_mul, mul_neg, inv_inv.
  reflexivity.
Qed.

End Signs.
