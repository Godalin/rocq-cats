From Cats Require Import
  Algebra.Ring.Core
  Instance.Nat.Semiring.

Local Open Scope algebra_scope.

(** The same expressions must select the two different components. *)

Example arithmetic (x y : NatSemiring)
  : x ⋅ y + 1 = (x * y + 1)%nat
  := eq_refl.

Example natural_zero (x : NatCommSemiring) : x ⋅ 0 = (x * 0)%nat
  := eq_refl.

Section Operations.
Universes u e l.
Constraint u < e, e < l.
Context (R : Ring@{u e l}) (x y z : R).

Example chosen_ops
  : RingOfIsRingOps R (Ring_hasMul R) (Ring_hasAdd R)
      (RingToIsRingOps R) = R
  := eq_refl.

Example ring_product : x ⋅ y = @mul R (Ring_hasMul R) x y := eq_refl.
Example ring_sum : x + y = @mul R (Ring_hasAdd R) x y := eq_refl.

Example derived_zero : x ⋅ 0 ≈S (0 : R).
Proof. rewrite mul_zero_r. reflexivity. Qed.

Example rewrite_negative (H : x ≈S y) : - x + z ≈S - y + z.
Proof. rewrite H. reflexivity. Qed.

Example distribute : (x + y) ⋅ z ≈S x ⋅ z + y ⋅ z.
Proof. rewrite mul_add_r. reflexivity. Qed.

Example shared_semiring
  : SemiringToAddMonoid (RingToSemiring R) = RingToAddMonoid R
  := eq_refl.

End Operations.

Example shared_rng (R : CommRing)
  : RingToRng (CommRingToRing R) = CommRngToRng (CommRingToCommRng R)
  := eq_refl.

Example commutative_product {R : CommRng} (x y : R)
  : x ⋅ y ≈S y ⋅ x.
Proof. apply mul_comm. Qed.
