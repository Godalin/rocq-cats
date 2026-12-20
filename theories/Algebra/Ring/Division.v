From Cats Require Export
  Algebra.Ring.Core.
From Cats.Set Require Import
  Subset.

#[local]
Open Scope ring_scope.

(** * Division Rings and Fields

    A nonzero element refutes equality to the additive identity.
    No decision procedure for equality is needed. *)

(** * 除环与域

    非零元素带有否定它等于加法零元的见证，无需判定相等。 *)

Definition nonzero {R : RingOps} (x : R)
  := ¬ (x ≈S 0).

(** Choose a right inverse only on nonzero inputs. The left inverse
    law and independence of the nonzero witness follow below. *)

(** 只为非零输入选择右逆。左逆律及对非零见证的无关性由下文推出。 *)

Minks.Mixin HasReciprocal (S : SetC)
    (A : HasMagma S) (Z : @HasUnit S A)
  extends HasUnit S
  :=
  { one_nonzero : ¬ (mul_unit ≈S @mul_unit S A Z)
  ; recip (x : S) : (¬ (x ≈S @mul_unit S A Z)) → S
  ; mul_recip_r (x : S) (h : ¬ (x ≈S @mul_unit S A Z))
    : mul x (recip x h) ≈S mul_unit
  }.

Arguments recip {_ _ _ _ _ _} _ _.
Arguments mul_recip_r {_ _ _ _ _ _} _ _.

Minks.Struct DivRing
  extends Ring
  with  hasReciprocal
        : HasReciprocal [baseSet, hasAdd, hasZero, hasMul, hasOne].

Canonical DivRingToRng.

(** View discovery is local to a module. Expose the inherited
    operation keys on the carrier of the division ring. *)

(** 视图自动发现限于同一模块。这里在除环的底层广集上
    指明继承的运算键。 *)

Canonical DivRingToRingOps (D : DivRing)
  : RingOps
  := MakeRingOps D (DivRing_hasMul D) (DivRing_hasAdd D)
       (DivRing_isAddAssoc D) (DivRing_hasZero D)
       (DivRing_isAddComm D).

(** List the multiplicative commutative monoid first so [mul_comm]
    selects multiplication even though addition also commutes. *)

(** 先列出乘法交换幺半群，使 [mul_comm] 默认选取乘法的交换律。 *)

Minks.Struct Field
  extends CommMonoid, CommRing, DivRing
  exports IsField [Ring].

Canonical FieldToRng.
Canonical FieldToRing.
Canonical FieldToDivRing.

Canonical FieldToRingOps (F : Field)
  : RingOps
  := MakeRingOps F (Field_hasMul F) (Field_hasAdd F)
       (Field_isAddAssoc F) (Field_hasZero F) (Field_isAddComm F).

(** ** Nonzero Elements

    A second right inverse lets us apply uniqueness of a two-sided
    inverse. This works even when multiplication is noncommutative. *)

(** ** 非零元素

    再取一次右逆，即可应用双侧逆的唯一性。乘法不必交换。 *)

Section Reciprocals.
Context {D : DivRing}.

Lemma one_ne_zero
  : nonzero (1 : D).
Proof.
  exact (@one_nonzero D _ _ _ _ (DivRing_hasReciprocal D)).
Qed.

Lemma recip_nonzero (x : D) (hx : nonzero x)
  : nonzero (recip x hx).
Proof.
  intro E. apply one_ne_zero.
  transitivity (x ⋅ recip x hx).
  - symmetry. apply mul_recip_r.
  - rewrite E.
    exact (mul_zero_r (IsAbsorbing := Rng_IsAbsorbing (R := D)) x).
Qed.

Lemma recip_recip (x : D)
    (hx : nonzero x) (hy : nonzero (recip x hx))
  : recip (recip x hx) hy ≈S x.
Proof.
  symmetry. apply (mul_inv_unique (recip x hx)); apply mul_recip_r.
Qed.

Lemma mul_recip_l (x : D) (hx : nonzero x)
  : recip x hx ⋅ x ≈S 1.
Proof.
  transitivity (recip x hx ⋅ recip (recip x hx) (recip_nonzero x hx)).
  - apply mul_proper; [reflexivity|symmetry; apply recip_recip].
  - apply mul_recip_r.
Qed.

Lemma recip_proper {x y : D}
    (hx : nonzero x) (hy : nonzero y)
    (H : x ≈S y)
  : recip x hx ≈S recip y hy.
Proof.
  apply (mul_inv_unique x).
  - apply mul_recip_l.
  - rewrite H. apply mul_recip_r.
Qed.

Lemma mul_nonzero (x y : D)
    (hx : nonzero x) (hy : nonzero y)
  : nonzero (x ⋅ y : D).
Proof.
  intro E. apply hy.
  transitivity (recip x hx ⋅ (x ⋅ y)).
  - rewrite <- mul_assoc, mul_recip_l, mul_unit_l. reflexivity.
  - rewrite E.
    exact (mul_zero_r (IsAbsorbing := Rng_IsAbsorbing (R := D))
      (recip x hx)).
Qed.

End Reciprocals.

(** ** The Multiplicative Group

    Subset equality forgets the witnesses. Product and inverse
    compute on the underlying elements of the division ring. *)

(** ** 乘法群

    子集相等忽略非零见证，乘法与逆运算在除环元素上计算。 *)

Section Units.
Universes u e l v k.
Context (D : DivRing@{u e l}).

Definition NonzeroS
  : SetC@{v e}
  := SubsetS@{e v u e} D nonzero.

#[program]
Definition NonzeroMonoid
  : Monoid@{v e k}
  := MakeMonoid NonzeroS
    {|mul x y := (x.1 ⋅ y.1; mul_nonzero x.1 y.1 x.2 y.2)
    ; mul_proper := _
    |}
    {|mul_assoc := _|}
    {|mul_unit := ((1 : D); one_ne_zero)
    ; isUnit :=
      {|mul_unit_l := _
      ; mul_unit_r := _
      |}
    |}.
Next Obligation. intros x y H u v K. apply mul_proper; assumption. Qed.
Next Obligation. apply mul_assoc. Qed.
Next Obligation. apply mul_unit_l. Qed.
Next Obligation. apply mul_unit_r. Qed.

(** Reciprocals supply the inverse on the nonzero monoid. *)

(** 倒数给出非零元幺半群上的逆。 *)

#[global, program]
Instance NonzeroMonoid_HasInv
  : HasInv NonzeroMonoid
  :=
  {|inv x := (recip x.1 x.2; recip_nonzero x.1 x.2)
  ; isInv :=
    {|mul_inv_l := _
    ; mul_inv_r := _
    |}
  |}.
Next Obligation. apply mul_recip_l. Qed.
Next Obligation. apply mul_recip_r. Qed.

Definition NonzeroGroup
  : Group@{v e k}
  := GroupOfMonoid NonzeroMonoid _.

End Units.

(** Over a field this very group is abelian. *)

(** 在域上，这个乘法群是阿贝尔群。 *)

Section FieldUnits.
Universes u e l v k.
Context (F : Field@{u e l}).

#[global, program]
Instance NonzeroGroup_IsCommMagma
  : IsCommMagma (NonzeroGroup@{u e l v k} F)
  := {|mul_comm := _|}.
Next Obligation. apply mul_comm. Qed.

Definition NonzeroAbGroup
  : AbGroup@{v e k}
  := AbGroupOfGroup (NonzeroGroup F) _.

End FieldUnits.
