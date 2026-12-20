From Cats Require Import
  Algebra.Linear.Morphism
  Algebra.Ring.Morphism
  Algebra.Ring.Division
  Instance.Bool.Commutative
  Instance.Bool.Field.

(** Both object and map packing follow the ordinary imports. *)

Section MapInterface.
Context (M N : Monoid) (f : M →r N).

Timeout 3 Fail Definition no_map : MonoidMap M N := f.
Timeout 3 Fail Definition no_view : IsMonoidMap M N f := _.

Context (H : IsMonoidMap M N f).

Definition from_view
  : MonoidMap M N
  := f.

Example same_view
  : from_view = MonoidMapOfIsMonoidMap f H
  := eq_refl.

Example selected_view (K : IsMonoidMap M N f)
  : MonoidMapToIsMonoidMap (MonoidMapOfIsMonoidMap f K) = K
  := eq_refl.

End MapInterface.

(** Multiplicativity alone suffices once the target has inverses. *)

Section DerivedUnit.
Context (M N : Monoid) (f : MagmaMap M N).

Timeout 3 Fail Definition without_inv : MonoidMap M N := f.

Context `{!HasInv N}.

Definition with_inv
  : MonoidMap M N
  := f.

Example same_multiplication
  : MonoidMapToMagmaMap M N with_inv = f
  := eq_refl.

Example derived_unit
  : f 1%alg ≈S 1%alg.
Proof. apply map_one. Qed.

End DerivedUnit.

Section AbelianInterface.
Context (S : SetC) (H : HasAbGroup S).

Example inferred_abelian
  : AbGroupOfHasAbGroup S = AbGroupOfHasAbGroup S H
  := eq_refl.

Example selected_abelian (K : HasAbGroup S)
  : AbGroup_hasMagma (AbGroupOfHasAbGroup S K)
    = HasAbGroup_hasMagma K
  := eq_refl.

End AbelianInterface.

(** A whole base can also supply the fixed data. *)

Section BaseSet.
Context (S : SetC).

Timeout 3 Fail Definition missing_operation : Magma := S.

Context (M : HasMagma S).

Definition on_set
  : Magma
  := S.

Example chosen_operation
  : Magma_hasMagma on_set = M
  := eq_refl.

End BaseSet.

(** Each default packer uses the selected components directly.
    A unit without associativity cannot supply a monoid. *)

Section MultiplicativePacking.
Context (S : SetC) (M : HasMagma S) (U : @HasUnit S M).

Timeout 3 Fail Definition missing_assoc : Monoid := S.

Context (A : @IsSemigroup S M).

Example flat_semigroup
  : (S : Semigroup) = MakeSemigroup S M A
  := eq_refl.

Example flat_monoid
  : (S : Monoid) = MakeMonoid S M A U
  := eq_refl.

Example flat_one
  : (1%alg : S) = @mul_unit S M U
  := eq_refl.

Timeout 3 Fail Definition missing_inverse : Group := S.

Context (I : @HasInv S M U).

Example flat_group
  : (S : Group) = MakeGroup S M A U I
  := eq_refl.

End MultiplicativePacking.

(** The two operations share a carrier, but their laws must
    follow the operation selected by distributivity. *)

Section TwoOperations.
Context (S : SetC)
  (M : HasMagma S) (A : @IsSemigroup S M) (U : @HasUnit S M)
  (N : HasMagma S) (B : @IsSemigroup S N) (Z : @HasUnit S N)
  (C : @IsCommMagma S N).

Timeout 10 Fail Definition no_distributivity : Semiring := S.

Context (D : IsDistributive S N M).

Timeout 10 Fail Definition no_absorption : Semiring := S.

Section Semirings.
Context (H : IsAbsorbing S N M Z).

Example flat_semiring
  : (S : Semiring) = MakeSemiring S M A U N B Z C D H
  := eq_refl.

Timeout 10 Fail Definition only_add_commutes : CommSemiring := S.

Context (K : @IsCommMagma S M).

Example flat_comm_semiring
  : (S : CommSemiring) = MakeCommSemiring S M A U K N B Z C D H
  := eq_refl.

End Semirings.

Timeout 10 Fail Definition no_negation : Ring := S.

Context (I : @HasInv S N Z).

Example flat_rng
  : (S : Rng) = MakeRng S M A N B Z I C D
  := eq_refl.

Example flat_ring
  : (S : Ring) = MakeRing S M A U N B Z I C D
  := eq_refl.

Context (K : @IsCommMagma S M).

Example flat_comm_rng
  : (S : CommRng) = MakeCommRng S M K A N B Z I C D
  := eq_refl.

Example flat_comm_ring
  : (S : CommRing) = MakeCommRing S M A U K N B Z I C D
  := eq_refl.

Timeout 10 Fail Definition no_reciprocal : Field := S.

Context (L : @HasReciprocal S N Z M U).

Example flat_div_ring
  : (S : DivRing) = MakeDivRing S M A U N B Z I C D L
  := eq_refl.

Example flat_field
  : (S : Field) = MakeField S M A U K N B Z I C D L
  := eq_refl.

End TwoOperations.

Section ScalarAction.
Context (R : Ring) (V : AbGroup).

Timeout 3 Fail Definition no_action : LeftModule R := V.

Context (H : HasScalarAction R V).

Example selected_action
  : (V : LeftModule R) = MakeLeftModule R V H
  := eq_refl.

End ScalarAction.

Section Parents.

(** Compare staged packing with direct packing below. *)

Section Chain.
Context (M : Magma) (A : IsSemigroup M) (U : HasUnit M)
  (I : @HasInv M (Magma_hasMagma M) U).

Definition by_steps
  : Group
  := ((M : Semigroup) : Monoid).

Example retains_magma
  : GroupToMagma by_steps = M
  := eq_refl.

End Chain.

(** The two paths preserve the same monoid, including its laws. *)

Section Abelian.
Context (M : Monoid).

Timeout 3 Fail Definition missing_inv : Group := M.

Context (I : HasInv M).

Definition as_group
  : Group
  := M.

Example same_parent
  : GroupToMonoid as_group = M
  := eq_refl.

Timeout 3 Fail Definition missing_comm : AbGroup := as_group.

Context (C : IsCommMagma M).

Definition via_group
  : AbGroup
  := (M : Group).

Definition via_comm
  : AbGroup
  := (M : CommMonoid).

Example abelian_diamond
  : via_group = via_comm
  := eq_refl.

End Abelian.

(** A zero for addition cannot supply the missing one.
    Without the cut, a missing unit leads to the search
    HasUnit -> IsRingOps -> RingOfRng -> HasUnit.
    The cut blocks that return through the relative interface. *)

Section Unit.
Context (R : Rng).

Timeout 3 Fail Definition missing_one : Ring := R.
Timeout 3 Fail Definition no_mul_unit : R := 1%ring.
Timeout 3 Fail Definition no_semiring : Semiring := R.

(** A given interface can still supply the missing unit. *)

Section GivenOps.
Context (Q : IsRingOps R (Rng_hasMul R) (Rng_hasAdd R)).

Definition from_ops
  : Ring
  := R.

Example keeps_ops_unit
  : Ring_hasOne from_ops = IsRingOps_hasOne Q
  := eq_refl.

End GivenOps.

Context (U : @HasUnit R (Rng_hasMul R)).

Definition with_one
  : Ring
  := R.

Example same_zero
  : Ring_hasZero with_one = Rng_hasZero R
  := eq_refl.

Example selected_one
  : Ring_hasOne with_one = U
  := eq_refl.

(** Multiplication keeps its key even when addition also has a unit.
    The independent missing law is supplied by [Rng_IsAbsorbing]. *)

Fail Check MonoidViaRng.
Example notation_one
  : (1%ring : R) = @mul_unit R (Rng_hasMul R) U
  := eq_refl.
Example absorption
  : Semiring_isAbsorbing (R : Semiring) = @Rng_IsAbsorbing R
  := eq_refl.
Timeout 3 Fail Definition missing_comm : CommSemiring := R.
Context (C : @IsCommMagma R (Rng_hasMul R)).
Example cross_pack
  : (R : CommSemiring)
    = MakeCommSemiring R (Rng_hasMul R) (Rng_isSemigroup R)
        U C (Rng_hasAdd R) (Rng_isAddAssoc R)
        (Rng_hasZero R) (Rng_isAddComm R)
        (Rng_isDistrib R) (@Rng_IsAbsorbing R)
  := eq_refl.

End Unit.

Section ReverseOverlap.
Context (S : Semiring).
Timeout 3 Fail Definition no_negative : Ring := S.
Context (N : @HasInv S (Semiring_hasAdd S) (Semiring_hasZero S)).
Example keep_negative
  : Ring_hasNeg (S : Ring) = N
  := eq_refl.
Example keep_mul
  : Ring_hasMul (S : Ring) = Semiring_hasMul S
  := eq_refl.
End ReverseOverlap.

(** Add commutativity and reciprocals in either order. *)

Section Fields.
Context (R : Ring).

Timeout 3 Fail Definition missing_mul_comm : CommRing := R.

Context (C : IsCommMagma R).

Timeout 3 Fail Definition missing_recip : Field := (R : CommRing).

Context (D : HasReciprocal R (Ring_hasAdd R) (Ring_hasZero R)).

Definition via_div_ring
  : Field
  := (R : DivRing).

Definition via_comm_ring
  : Field
  := (R : CommRing).

Example field_diamond
  : via_div_ring = via_comm_ring
  := eq_refl.

Example same_ring
  : FieldToRing via_div_ring = R
  := eq_refl.

End Fields.

(** A second proof of multiplicativity must not replace the
    inherited one. Only the unit and additive laws are missing. *)

Section MapParents.
Context (R S : Ring) (f : MagmaMap R S).

Timeout 3 Fail Definition missing_unit : MonoidMap R S := f.

Context (U : IsUnital R S f) (H : IsMagmaMap R S f).

Definition unital
  : MonoidMap R S
  := f.

Example same_magma_map
  : MonoidMapToMagmaMap R S unital = f
  := eq_refl.

Example unital_parent
  : unital = MonoidMapOfMagmaMap f U
  := eq_refl.

Timeout 3 Fail Definition missing_add : RingMap R S := unital.

Context (A : IsMagmaMap (MakeMagma R (Ring_hasAdd R))
    (MakeMagma S (Ring_hasAdd S)) f).

Definition via_monoid_map
  : RingMap R S
  := unital.

Example selected_add
  : RingMap_isAdditive via_monoid_map = A
  := eq_refl.

Example explicit_fields
  : RingMap_isMultiplicative R S (MakeRingMap f H U A) = H
  := eq_refl.

Example ring_parent
  : via_monoid_map = RingMapOfMonoidMap unital A
  := eq_refl.

End MapParents.

Section Linear.
Context {R : Ring} (V W : LeftModule R) (f : MagmaMap V W).

Timeout 3 Fail Definition missing_scale : LinearMap V W := f.

Context (L : IsScaleMap V W f).

Definition linear
  : LinearMap V W
  := f.

Example same_additive_map
  : LinearMapToMagmaMap V W linear = f
  := eq_refl.

Example linear_parent
  : linear = LinearMapOfMagmaMap f L
  := eq_refl.

End Linear.

End Parents.

(** A direct registration copies the ancestor projections and
    asks only for the missing components. *)

Section Ancestors.

Section FromSemigroup.
Universes u e l.
Constraint u < e, e < l.
Context (S : Semigroup@{u e l}).

Timeout 3 Fail Definition missing_both : Group := S.

Context (U : HasUnit S).

Timeout 3 Fail Definition need_inverse : Group := S.

(** The second unit has no matching inverse. *)

Context (I : @HasInv S (Semigroup_hasMagma S) U) (V : HasUnit S).

Definition from_semigroup
  : Group@{u e l}
  := S.

Example same_as_two_steps
  : from_semigroup = GroupOfMonoid (MonoidOfSemigroup S U) I
  := eq_refl.

Example inherited_semigroup
  : GroupToSemigroup from_semigroup = S
  := eq_refl.

End FromSemigroup.

Section FromMonoid.
Context (M : Monoid) (I : HasInv M) (C : IsCommMagma M).

Definition abelian
  : AbGroup
  := M.

Example same_as_diamond
  : abelian = via_group M I C
  := eq_refl.

End FromMonoid.

Section FromRing.
Context (R : Ring) (C : IsCommMagma R)
  (D : HasReciprocal R (Ring_hasAdd R) (Ring_hasZero R)).

Definition field
  : Field
  := R.

Example same_as_div_ring
  : field = via_div_ring R C D
  := eq_refl.

End FromRing.

(** The two missing components can also come from one export. *)

Definition from_relative (R : Ring) (F : IsField R)
  : Field
  := R.

Example same_as_export (R : Ring) (F : IsField R)
  : from_relative R F = FieldOfIsField R F
  := eq_refl.

Section FromMagmaMap.
Context (R S : Ring) (f : MagmaMap R S) (U : IsUnital R S f).

Timeout 3 Fail Definition need_add : RingMap R S := f.

Context (A : IsMagmaMap (MakeMagma R (Ring_hasAdd R))
    (MakeMagma S (Ring_hasAdd S)) f).

Definition ring_map
  : RingMap R S
  := f.

Example same_as_monoid_map
  : ring_map = via_monoid_map R S f U A
  := eq_refl.

End FromMagmaMap.

End Ancestors.

(** The same three steps from a magma, in one application. *)

Section FromMagma.
Context (M : Magma) (A : IsSemigroup M) (U : HasUnit M)
  (I : @HasInv M (Magma_hasMagma M) U).

Definition from_magma
  : Group
  := M.

Example same_as_three_steps
  : from_magma = by_steps M A U I
  := eq_refl.

End FromMagma.

(** Identity and composition use the underlying respectful maps. *)

Section UnderlyingMaps.

Section MagmaMaps.
Context {M N P : Magma} (f : M →r N) (g : N →r P).

Timeout 3 Fail Definition no_law : MagmaMap M N := f.

Context (F : IsMagmaMap M N f) (G : IsMagmaMap N P g).

Definition magma_id
  : MagmaMap M M
  := id_resp.

Definition magma_comp
  : MagmaMap M P
  := g ∘r f.

Example selected_law
  : MagmaMap_isMultiplicative M P magma_comp
    = comp_resp_IsMagmaMap G F
  := eq_refl.

End MagmaMaps.

Section MonoidMaps.
Context {M N P : Monoid} (f : MonoidMap M N) (g : MonoidMap N P).

Definition monoid_id
  : MonoidMap M M
  := id_resp.

Definition monoid_comp
  : MonoidMap M P
  := g ∘r f ∘r id_resp.

Example computes (x : M)
  : monoid_comp x = g (f x)
  := eq_refl.

End MonoidMaps.

Section LinearMaps.
Context {R : Ring} {V W X : LeftModule R}
  (f : LinearMap V W) (g : LinearMap W X).

Definition linear_id
  : LinearMap V V
  := id_resp.

Definition linear_comp
  : LinearMap V X
  := g ∘r f.

End LinearMaps.

(** Check both instances on the same underlying ring map. *)

Section RingMaps.
Context {R S T : Ring} (f : RingMap R S) (g : RingMap S T).

Definition ring_id
  : RingMap R R
  := id_resp.

Definition ring_comp
  : RingMap R T
  := g ∘r f.

Example keeps_addition
  : RingMap_isAdditive ring_comp
    = comp_resp_IsMagmaMap (RingMap_isAdditive g)
        (RingMap_isAdditive f)
  := eq_refl.

Example keeps_multiplication
  : RingMap_isMultiplicative R T ring_comp
    = comp_resp_IsMagmaMap (RingMap_isMultiplicative S T g)
        (RingMap_isMultiplicative R S f)
  := eq_refl.

End RingMaps.

End UnderlyingMaps.

(** ** Reverse Packing for Additive Notation

    These checks use the public projections and canonical packers. *)

Module AdditivePacking.

#[local]
Open Scope additive_scope.

Section Components.
Context {S : SetC} `{M : !HasMagma S} (x y : S).

Timeout 3 Fail Definition missing_comm := x + y.

Context `{C : !@IsCommMagma S M}.

Example from_operation
  : x + y = @mul S M x y
  := eq_refl.

Context `{A : !@IsSemigroup S M}.

Timeout 3 Fail Definition missing_unit : S := 0.

Context `{U : !@HasUnit S M}.

Example from_unit
  : (0 : S) = @mul_unit S M U
  := eq_refl.

Timeout 3 Fail Definition missing_inv := - x.

Context `{I : !@HasInv S M U}.

Example from_inv
  : - x = @inv S M U I x
  := eq_refl.

Example cancel (E : x ≈S y)
  : - x + y ≈S 0.
Proof. rewrite E, mul_inv_l. reflexivity. Qed.

End Components.

(** Competing local instances cannot redirect a packed argument. *)

Section Stored.
Context (B : AbGroup) (x y : B)
  `{H : !HasCommMagma B} `{D : !HasCommMonoid B} `{I : !HasInv B}.

Example stored_sum
  : x + y = (x ⋅ y)%alg
  := eq_refl.

Example stored_zero
  : (0 : B) = (1%alg : B)
  := eq_refl.

Example stored_neg
  : - x = (x⁻¹)%alg
  := eq_refl.

Fail Definition redirected_sum
  : x + y = @mul B (@HasCommMagma_hasMagma B H) x y
  := eq_refl.

End Stored.

Section Relative.
Context {S : SetC} `{H : !HasAbGroup S} (x y : S).

Definition inferred_group
  : AbGroup
  := S.

Example same_group
  : inferred_group = AbGroupOfHasAbGroup S
  := eq_refl.

Example same_witness
  : AbGroupToHasAbGroup inferred_group = H
  := eq_refl.

Example relative_cancel (E : x ≈S y)
  : - x + y ≈S 0.
Proof. rewrite E, mul_inv_l. reflexivity. Qed.

End Relative.

(** An unbundled carrier admits two commutative operations.
    A leading negative exposes the group, but a trailing negative
    can be checked at the same carrier with another operation.
    In either position zero requires a unit for the chosen sum
    through [CommMonoidOfCommMagma]. *)

Section TwoOperations.
Context {S : SetC} `{H : !HasAbGroup S} `{D : !HasCommMagma S}
  (x y : S).

Definition packed
  := ((- x + y)%add, (x + - y)%add,
      (0 + x)%add, (x + 0)%add).

(** Fix the group before choosing an operation. *)

Definition fixed
  := let B := AbGroupOfHasAbGroup S in
     let a : B := x in
     let b : B := y in
     ((- a + b)%add, (a + - b)%add,
      (0 + a)%add, (a + 0)%add).

End TwoOperations.

(** Xor has zero [false] and identity negation. Conjunction is
    available only as a second commutative operation. *)

Definition xor_group
  : HasAbGroup BoolS
  := AbGroupToHasAbGroup BoolS_AbGroup.

Definition conjunction
  : HasCommMagma BoolS
  := CommMagmaToHasCommMagma BoolCommRing.

Example packed_mixes_operations
  : @packed BoolS xor_group conjunction true true
    = (false, true, true, true)
  := eq_refl.

Example fixed_uses_xor
  : @fixed BoolS xor_group true true
    = (false, false, true, true)
  := eq_refl.

End AdditivePacking.
