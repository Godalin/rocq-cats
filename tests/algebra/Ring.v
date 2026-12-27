From Stdlib Require Import ZArith.ZArith.
From Cats Require Import
  Algebra.Ring.Quotient
  Algebra.Ring.Initial
  Data.Bool.Field
  Data.Nat.Semiring.

Local Open Scope ring_scope.

(** Each key selects its own minimal record. The two operations
    have the same type and different identities. *)

Section KeyViews.
Universes u p l.
Constraint u < p, p < l.

Example original_magma
  : ViewHasMagma@{u p l} = Magma@{u p l}
  := eq_refl.

Example associative
  : ViewIsSemigroup@{u p l} = Semigroup@{u p l}
  := eq_refl.

Example unit_without_assoc (S : SetC) (M : HasMagma S)
    (U : @HasUnit S M)
  : ViewHasUnit_hasUnit (MakeViewHasUnit S M U) = U
  := eq_refl.

Example whole_set (M : Magma)
  : ViewBaseSet_baseSet (M : ViewBaseSet) = MagmaToSetC M
  := eq_refl.

Context (R : Field).

Example original_role
  : ViewHasMagma_hasMagma (R : ViewHasMagma) = Field_hasMul R
  := eq_refl.

Example multiplicative_role
  : ViewHasMul_hasMul (R : ViewHasMul) = Field_hasMul R
  := eq_refl.

Example additive_role
  : ViewHasAdd_hasAdd (R : ViewHasAdd) = Field_hasAdd R
  := eq_refl.

Example additive_unit
  : ViewHasZero_hasZero (R : ViewHasZero) = Field_hasZero R
  := eq_refl.

(** The inner product must not supply the outer addition. *)

Example mixed_roles (x y : R)
  : @bop _ (ViewHasAdd_hasAdd _)
      (@bop _ (ViewHasMul_hasMul _) x y)
      (@bop_unit _ _ (ViewHasZero_hasZero _))
    = x ⋅ y + 0
  := eq_refl.

Fail Definition monoid_has_no_addition (M : Monoid) (x y : M)
  : M
  := @bop _ (ViewHasAdd_hasAdd _) x y.

Fail Definition wrong_role
  : ViewHasAdd_hasAdd (R : ViewHasAdd) = Field_hasMul R
  := eq_refl.

End KeyViews.

(** Requesting multiplication and zero brings in addition before
    its unit. Both operations use the same setoid. *)

Example minimal_ops (S : SetC) (M A : HasMagma S)
    (Z : @HasUnit S A)
  : RingOps_hasZero (MakeRingOps S M A Z) = Z
  := eq_refl.

Example selected_magma (R : RingOps) (other : HasMagma R)
  : Magma_hasMagma (R : Magma) = RingOps_hasMul R
  := eq_refl.

Example minimal_sum (R : RingOps) (x y : R)
  : x + y = @bop R (RingOps_hasAdd R) x y
  := eq_refl.

(** A leading zero must determine the same operations as the
    following product, without a type annotation on the numeral. *)

Example leading_zero (R : RingOps) (x : R)
  : 0 + 0 ⋅ x ≈S 0 ⋅ x.
Proof. rewrite unit_l. reflexivity. Qed.

(** A law on multiplication alone cannot justify a sum rewrite. *)

Fail Definition wrong_comm (R : RingOps)
    (H : @IsCommMagma R (RingOps_hasMul R)) (x y : R)
  : x + y ≈S y + x
  := comm x y.

Example selected_comm (R : RingOps)
    (H : @IsCommMagma R (RingOps_hasAdd R)) (x y : R)
  : x + y ≈S y + x.
Proof. rewrite comm. reflexivity. Qed.

(** Selecting addition does not give multiplication the same laws. *)

Section SeparateLaws.
Context (R : RingOps) (x y z : R)
  (H : @IsSemigroup R (RingOps_hasAdd R)).

Example sum_assoc
  : x + y + z ≈S x + (y + z).
Proof. rewrite assoc. reflexivity. Qed.

Fail Definition product_assoc
  : x ⋅ y ⋅ z ≈S x ⋅ (y ⋅ z)
  := assoc x y z.

End SeparateLaws.

(** Both unit laws hold without an inverse. *)

Example both_units (R : Semiring) (x y : R)
  : (0 + x) ⋅ (y ⋅ 1) ≈S x ⋅ y.
Proof. rewrite unit_r, unit_l. reflexivity. Qed.

Fail Definition semiring_inverse (R : Semiring) (x : R)
  := inv_l (hasMagma := RingOps_hasMul R) x.

(** A competing group keeps its explicit projection, but ring
    negation always uses the additive inverse chosen by the rng. *)

Example explicit_inverse (S : SetC) (A : HasAbGroup S)
  : HasAbGroup_hasInv A = @HasAbGroup_hasInv S A
  := eq_refl.

Example rng_negation (R : Rng) (x : R)
  : - x = @inv R _ _ (Rng_hasNeg R) x
  := eq_refl.

Example selected_negation (R : Ring) (A : HasAbGroup R) (x : R)
  : - x = @inv R _ _ (Ring_hasNeg R) x
  := eq_refl.

(** The same expressions must select the two different components. *)

Example arithmetic (x y : NatSemiring)
  : x ⋅ y + (1 : NatSemiring) = (x * y + 1)%nat
  := eq_refl.

Example natural_zero (x : NatCommSemiring)
  : x ⋅ 0 = (x * 0)%nat
  := eq_refl.

(** A single commutative operation cannot supply both keys. *)

Fail Definition ambiguous_sum (M : CommMonoid) (x y : M)
  : M
  := x + y.

Fail Definition monoid_ring_one (M : Monoid)
  : M
  := 1%ring.

Example ring_one (R : Ring)
  : (1%ring : R) = @bop_unit R _ (Ring_hasOne R)
  := eq_refl.

(** Packing the abelian group selects addition. The inherited
    monoid still selects multiplication. *)

Example rng_additive (R : Rng)
  : AbGroup_hasMagma (AbGroupOfHasAbGroup R) = Rng_hasAdd R
  := eq_refl.

Example comm_rng_additive (R : CommRng)
  : AbGroup_hasUnit (AbGroupOfHasAbGroup R) = CommRng_hasZero R
  := eq_refl.

Example comm_ring_additive (R : CommRing)
  : AbGroup_hasInv (AbGroupOfHasAbGroup R) = CommRing_hasNeg R
  := eq_refl.

Example comm_ring_multiplicative (R : CommRing)
  : Monoid_hasMagma (R : Monoid) = CommRing_hasMul R
  := eq_refl.

(** A product still determines which operation to use for the sum. *)

Example rng_mix (R : Rng) (x y z : R)
  : x ⋅ y + z
    = @bop R (Rng_hasAdd R) (@bop R (Rng_hasMul R) x y) z
  := eq_refl.

Example semiring_mix (S : Semiring) (x y : S)
  : x ⋅ y + 1
    = @bop S (Semiring_hasAdd S)
        (@bop S (Semiring_hasMul S) x y)
        (@bop_unit S _ (Semiring_hasOne S))
  := eq_refl.

(** A semiring alone supplies its additive commutative monoid. *)

Definition semiring_addition (S : Semiring)
  : HasCommMonoid S
  := _.

Section Operations.
Universes u e l.
Constraint u < e, e < l.
Context (R : Ring@{u e l}) (x y z : R).

Example chosen_ops
  : RingOfIsRingOps R (Ring_hasMul R) (Ring_hasAdd R)
      (RingToIsRingOps R) = R
  := eq_refl.

Example ring_product : x ⋅ y = @bop R (Ring_hasMul R) x y := eq_refl.
Example ring_sum : x + y = @bop R (Ring_hasAdd R) x y := eq_refl.

(** A negative in the first argument must not redirect multiplication
    to the group operation of the additive view. *)

Example mixed_product : (- x) ⋅ y = @bop R (Ring_hasMul R) (- x) y
  := eq_refl.

Example additive_view
  : AbGroup_hasMagma (AbGroupOfHasAbGroup R) = Ring_hasAdd R
  := eq_refl.

Example mixed_assoc : x + y + z ≈S x + (y + z).
Proof. rewrite assoc. reflexivity. Qed.

Example both_assoc
  : x ⋅ y ⋅ z + y + z ≈S x ⋅ (y ⋅ z) + (y + z).
Proof. rewrite assoc, assoc. reflexivity. Qed.

Fail Definition ring_product_commutes
  : x ⋅ y ≈S y ⋅ x
  := comm x y.

Example derived_zero : x ⋅ 0 ≈S 0.
Proof.
  rewrite (mul_zero_r (IsAbsorbing := Rng_IsAbsorbing (R := R))).
  reflexivity.
Qed.

Example rewrite_negative (H : x ≈S y) : - x + z ≈S - y + z.
Proof. rewrite H. reflexivity. Qed.

Example distribute : (x + y) ⋅ z ≈S x ⋅ z + y ⋅ z.
Proof. rewrite mul_add_r. reflexivity. Qed.

Example shared_semiring
  : semiring_addition R
    = CommMonoidToHasCommMonoid (AbGroupOfHasAbGroup R)
  := eq_refl.

End Operations.

(** The same class occurs twice on a ring map. The usual projection
    selects multiplication, and the additive key selects addition. *)

Section RingMaps.
Context {R S T : Ring} (f g : Hom[RingCat] R S)
  (h : Hom[RingCat] S T) (x y : R).

Example multiplicative_key
  : f (x ⋅ y) ≈S f x ⋅ f y.
Proof. apply map_bop. Qed.

Example additive_key
  : f (x + y) ≈S f x + f y.
Proof. apply map_add. Qed.

Example rewrite_map (E : f ≈ g) (H : x ≈S y)
  : f x ≈S g y.
Proof. rewrite E, H. reflexivity. Qed.

Example forget_composite
  : fmap RingToMonoidF (h ∘ f) x = h (f x)
  := eq_refl.

Example additive_composite
  : fmap RingToAbGroupF (h ∘ f) x = h (f x)
  := eq_refl.

Example kernel_composite
  : ker[h ∘ f] x = PreimageIdeal f ker[h] x
  := eq_refl.

Example additive_zero_law
  : f 0 ≈S 0.
Proof. apply map_zero. Qed.

Example additive_negation
  : f (- x) ≈S - (f x).
Proof. apply map_neg. Qed.

Fail Definition wrong_operation
  : MonoidMap (AbGroupOfHasAbGroup R) (AbGroupOfHasAbGroup S)
  := f.

End RingMaps.

Section SeparateMapSizes.
Universes u e l v p k.
Constraint e < u, u < l, l < v, v < p, p < k.
Context (R : Ring@{u e l}) (S : Ring@{v p k}) (f : RingMap R S).

Example direct_and_inherited (x : R)
  : (f : MagmaMap R S) x = (f : MonoidMap R S) x
  := eq_refl.

(** Kernel membership lives at the target equality level. *)

Example kernel_at_target_size (x : R)
  : ker[f] x = (f x ≈S 0)
  := eq_refl.

Example rewrite_in_ideal (I : Ideal R) (x y : R)
    (E : x ≈S y) (h : I x)
  : I y.
Proof. rewrite <- E. exact h. Qed.

(** A predicate on the ring carries no explicit additive view. *)

Example rewrite_in_ideal_predicate
    (P : R → Type) `{!IsIdeal R P} (x y : R)
    (E : x ≈S y) (h : P x)
  : P y.
Proof. rewrite <- E. exact h. Qed.

Example ideal_additive_role (I : Ideal R) (x y : R)
    (hx : I x) (hy : I y)
  : I (x + y)
  := subgroup_bop (P := I) x y hx hy.

Example subring_rewrite (P : R → Type) `{!IsSubring R P}
    (x y : R) (E : x ≈S y) (h : P x)
  : P (y ⋅ 1).
Proof. rewrite <- E. exact (subring_mul x 1 h subring_one). Qed.

(** The same subring supplies both closures on the same carrier. *)

Example subring_operations (P : Subring R) (x : R) (h : P x)
  : P (x + x ⋅ 1)
  := subgroup_bop (P := P) x (x ⋅ 1) h
    (subring_mul x 1 h subring_one).

Example preimage_membership (P : Subring S) (x : R)
  : PreimageSubring f P x = P (f x)
  := eq_refl.

Example subring_inclusion (P : Subring S) (x : RingOfSubring P)
  : SubringInclusion P x = x.1
  := eq_refl.

Example image_product (x y : im[f])
  : (x ⋅ y).2.1 = x.2.1 ⋅ y.2.1
  := eq_refl.

(** Both maps compute on representatives, even when the image
    carries larger witnesses than the original domain. *)

Example quotient_to_image (x : R)
  : ((RingFirstIso f).1 (QuotientRingMap ker[f] x)).1
    = f x
  := eq_refl.

Example image_to_quotient (x : R) (y : S) (E : f x ≈S y)
  : (RingFirstIso f).2.1 (y; (x; E))
    = QuotientRingMap ker[f] x
  := eq_refl.

Example smaller_image (g : RingMap S R) (x : S)
  : ((RingFirstIso g).1 (QuotientRingMap ker[g] x)).1
    = g x
  := eq_refl.

End SeparateMapSizes.

(** When both operations commute, only the designated additive
    components may supply the sum and its unit. *)

Example two_monoids (R : CommRing) (x y z : R)
  : x ⋅ y + z = @bop R (CommRing_hasAdd R) (bop x y) z
  := eq_refl.

Example comm_ring_zero (R : CommRing)
  : (0 : R) = @bop_unit R _ (CommRing_hasZero R)
  := eq_refl.

(** The commutative parent is multiplicative. Select the additive
    bundle before switching to the single-operation scope. *)

Example comm_ring_additive_scope (R : CommRing) (x : R)
  : (0 + (x : AbGroupOfHasAbGroup R))%add = (0 + x)%ring
  := eq_refl.

Section LocalChoice.
Context (R : CommSemiring) (x : R).

Example comm_semiring_additive_scope
  : let A := CommMonoidOfHasCommMonoid R (semiring_addition R)
    in (0 + (x : A))%add = (0 + x)%ring
  := eq_refl.

(** Even a local choice of multiplication must leave zero alone. *)

#[local]
Instance selected_product
  : HasCommMonoid R
  := CommMonoidToHasCommMonoid R.

Example nonzero_uses_addition
  : nonzero x = (¬ (x ≈S 0))
  := eq_refl.

End LocalChoice.

Example comm_ring_product (R : CommRing) (x y : R)
  : bop x y = @bop R (CommRing_hasMul R) x y
  := eq_refl.

Section CompetingRoles.
Context (R : CommRing) (x y z : R)
  (A : HasAbGroup R) (M : HasMagma R).

Example commute_both
  : x ⋅ y + z ≈S z + y ⋅ x.
Proof. rewrite comm, (comm x y). reflexivity. Qed.

(** When the operands coincide, select the product by its key. *)

Example commute_product_only
  : (x + y) ⋅ (x ⋅ y) ≈S (x + y) ⋅ (y ⋅ x).
Proof.
  rewrite (comm (hasMagma := RingOps_hasMul R) x y).
  reflexivity.
Qed.

(** One proof of the exchange law serves both operations. *)

Example exchange_both
  : x ⋅ (y ⋅ z) + (y + z) ≈S y + (y ⋅ (x ⋅ z) + z).
Proof. rewrite comm_l, (comm_l x y z). reflexivity. Qed.

Example chosen_inverse
  : - x + x ≈S 0.
Proof. rewrite inv_l. reflexivity. Qed.

Example cancel_sum
  : y + x ≈S z + x → y ≈S z.
Proof. apply (cancel_r x). Qed.

End CompetingRoles.

Example shared_rng (R : CommRing)
  : RingToRng (CommRingToRing R) = CommRngToRng (CommRingToCommRng R)
  := eq_refl.

Example commutative_product {R : CommRng} (x y : R)
  : x ⋅ y ≈S y ⋅ x.
Proof. apply comm. Qed.

Example comm_rng_zero (R : CommRng) (x y : R)
  : (x + y) ⋅ 0
    = @bop R (CommRng_hasMul R)
        (@bop R (CommRng_hasAdd R) x y)
        (@bop_unit R _ (CommRng_hasZero R))
  := eq_refl.

(** These structures live outside the module that declares RingOps. *)

Example division_sum (D : DivRing) (x y : D)
  : x + y = @bop D (DivRing_hasAdd D) x y
  := eq_refl.

Section Division.
Universes u e l v k.
Constraint e < u, u < l, l < v, v < k.
Context (F : Field@{u e l}) (x y : F).

Example chosen_field : FieldOfIsField F (FieldToIsField F) = F
  := eq_refl.

(** Check the default operation before supplying an expected type. *)

Let swap := comm x y.

Example field_commutes
  : x ⋅ y ≈S y ⋅ x
  := swap.

Example field_mult_parent
  : CommMonoid_hasMagma (F : CommMonoid) = Field_hasMul F
  := eq_refl.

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
  : ((NonzeroUnitIso F).1 (x; h)).1 = x
  := eq_refl.

Example unit_backward (a : UnitGroup F)
  : ((NonzeroUnitIso F).2.1 a).1 = a.1
  := eq_refl.

End Division.

Example nonzero_map_computes {D E : DivRing}
    (f : RingMap D E) (x : D) (h : nonzero x)
  : (NonzeroMap f (x; h)).1 = f x
  := eq_refl.

Example characteristic_two
  : (1 : BoolField) + (1 : BoolField) = false
  := eq_refl.
Example bool_product
  : (1 : BoolField) ⋅ (1 : BoolField) = true
  := eq_refl.
Example bool_mul : bop (true : BoolField) true = true := eq_refl.
Example bool_inverse : recip (1 : BoolField) one_ne_zero = true := eq_refl.

Example zero_not_iso : ¬ @is_iso B(BoolField) tt tt (0 : BoolField).
Proof.
  intro i. apply (snd (nonzero_iff_iso (0 : BoolField)) i). reflexivity.
Qed.

(** Both relative sizes of carrier and equality are supported.
    The chosen arrow computes even on negative integers. *)

Section IntegerInitial.
Universes u p h o.
Constraint u < p, p < h, h < o.

Example integer_initial_above
  : HasInitial RingCat@{o h o h o u p}
  := RingCat_HasInitial.

Example integer_initial_below
  : HasInitial RingCat@{o h o h o p u}
  := RingCat_HasInitial.

Example integer_to_bool
  : (@init RingCat _ BoolRing) (-3)%Z = true
  := eq_refl.

Example integer_identity
  : (@init RingCat _ IntegerRing) (-3)%Z = (-3)%Z
  := eq_refl.

End IntegerInitial.
