From Cats Require Import
  Algebra.Ring.Category
  Instance.Bool.Field
  Instance.Nat.Semiring.

Local Open Scope ring_scope.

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

(** A negative in the first argument must not redirect multiplication
    to the group operation of the additive view. *)

Example mixed_product : (- x) ⋅ y = @mul R (Ring_hasMul R) (- x) y
  := eq_refl.

Example additive_view
  : AbGroup_hasMagma (RngToAbGroup R) = Ring_hasAdd R
  := eq_refl.

Example mixed_assoc : x + y + z ≈S x + (y + z).
Proof. rewrite add_assoc. reflexivity. Qed.

Example derived_zero : x ⋅ 0 ≈S (0 : R).
Proof. rewrite mul_zero_r. reflexivity. Qed.

Example rewrite_negative (H : x ≈S y) : - x + z ≈S - y + z.
Proof. rewrite H. reflexivity. Qed.

Example distribute : (x + y) ⋅ z ≈S x ⋅ z + y ⋅ z.
Proof. rewrite mul_add_r. reflexivity. Qed.

Example shared_semiring
  : Semiring_HasCommMonoid (RingToSemiring R) = Rng_HasCommMonoid R
  := eq_refl.

End Operations.

(** When both operations commute, only the designated additive
    components may supply the sum and its unit. *)

Example two_monoids (R : CommRing) (x y z : R)
  : x ⋅ y + z = @mul R (CommRing_hasAdd R) (mul x y) z
  := eq_refl.

Example comm_ring_zero (R : CommRing)
  : (0 : R) = @mul_unit R _ (CommRing_hasZero R)
  := eq_refl.

Example comm_ring_product (R : CommRing) (x y : R)
  : mul x y = @mul R (CommRing_hasMul R) x y
  := eq_refl.

Example commute_both (R : CommRing) (x y z : R)
  : x ⋅ y + z ≈S z + y ⋅ x.
Proof. rewrite add_comm, (mul_comm x y). reflexivity. Qed.

Example shared_rng (R : CommRing)
  : RingToRng (CommRingToRing R) = CommRngToRng (CommRingToCommRng R)
  := eq_refl.

Example commutative_product {R : CommRng} (x y : R)
  : x ⋅ y ≈S y ⋅ x.
Proof. apply mul_comm. Qed.

Section Division.
Universes u e l v k.
Constraint e < u, u < l, l < v, v < k.
Context (F : Field@{u e l}) (x y : F).

Example chosen_field : FieldOfIsField F (FieldToIsField F) = F
  := eq_refl.

Example field_commutes : x ⋅ y ≈S y ⋅ x.
Proof. apply mul_comm. Qed.

Example same_recip (h h' : nonzero x) : recip x h ≈S recip x h'.
Proof. apply (recip_proper h h'). reflexivity. Qed.

Example large_units : AbGroup@{v e k} := NonzeroAbGroup F.

Example inverse_computes (h : nonzero x)
  : (((x; h) : large_units)⁻¹)%alg.1 = recip x h
  := eq_refl.

Example iso_inverse (h : nonzero x)
  : (fst (nonzero_iff_iso x) h).1 = recip x h
  := eq_refl.

Example unit_forward (h : nonzero x)
  : ((NonzeroUnitIso F).1.1 (x; h)).1 = x
  := eq_refl.

Example unit_backward (a : UnitGroup F)
  : ((NonzeroUnitIso F).2.1.1 a).1 = a.1
  := eq_refl.

End Division.

Example characteristic_two : (1 : BoolField) + 1 = false := eq_refl.
Example bool_product : (1 : BoolField) ⋅ 1 = true := eq_refl.
Example bool_mul : mul (true : BoolField) true = true := eq_refl.
Example bool_inverse : recip (1 : BoolField) one_ne_zero = true := eq_refl.

Example zero_not_iso : ¬ @is_iso B(BoolField) tt tt 0.
Proof.
  intro i. apply (snd (nonzero_iff_iso (0 : BoolField)) i). reflexivity.
Qed.
