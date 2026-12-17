From Cats Require Export
  Algebra.Group.Core
  Algebra.Monoid.Commutative.
From Cats Require Import
  Algebra.Group.Equation.

Local Open Scope algebra_scope.

(** * Abelian Groups

    The group and the commutative monoid share their multiplication,
    associativity witness and unit. *)

(** * 阿贝尔群

    群和交换幺半群共享乘法、结合律见证及单位元。 *)

Minks.Struct AbGroup
  extends Group, CommMonoid
  exports HasAbGroup [baseSet].

(** Inversion preserves products in their original order when the group
    multiplication commutes. *)

(** 群乘法满足交换律时，取逆按原有次序保持乘积。 *)

Lemma inv_mul_comm {G : Group} `{HC : !IsCommMagma G} (x y : G)
  : (x ⋅ y)⁻¹ ≈S x⁻¹ ⋅ y⁻¹.
Proof.
  rewrite inv_mul. apply mul_comm.
Qed.

(** ** Additive Maps

    A respectful map preserving sums preserves zero by cancellation.
    It then takes negatives to negatives by uniqueness. *)

(** ** 加法映射

    保持和的保相等映射由消去律保持零元，再由唯一性保持相反数。 *)

Section AdditiveMaps.
Local Open Scope additive_scope.
Context {A B : AbGroup}.

Definition is_additive (f : A →r B)
  := ∀ x y, f (x + y) ≈S f x + f y.

Context {f : A →r B} (H : is_additive f).

Lemma additive_zero : f 0 ≈S 0.
Proof.
  apply (@mul_cancel_l B (f 0)).
  rewrite <- (H 0 0), mul_unit_l, mul_unit_r. reflexivity.
Qed.

Lemma additive_neg (x : A) : f (- x) ≈S - (f x).
Proof.
  apply (@inv_unique B). rewrite <- (H (- x) x), mul_inv_l.
  apply additive_zero.
Qed.

End AdditiveMaps.
