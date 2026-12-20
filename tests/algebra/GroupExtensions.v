From Cats Require Import
  Algebra.Group.Category
  Algebra.Group.Transport
  Instance.Bool.Commutative.

Local Open Scope algebra_scope.

(** * Fixed-Parent Group Extensions

    An inverse choice extends one exact monoid. Repacking must preserve its
    multiplication, unit, inverse and Type-valued law witnesses together. *)

Section UnchosenExtension.
Context (M : Monoid).

Fail Definition unchosen_group_extension
  : HasInv M
  := ltac:(typeclasses eauto).

Fail Definition unchosen_groupoid
  : IsGpd B(M)
  := ltac:(typeclasses eauto).

End UnchosenExtension.

(** ** Respectfulness of a Supplied Inverse

    Fix a monoid and a candidate operation with its inverse laws. Actual
    rewriting derives respectfulness without selecting a group extension. *)

Section CandidateRespectfulness.
Context {M : Monoid} {i : M → M}
  `{Hi : !IsInv M i}.

(** Candidate inversion rewrites inside multiplication using derived
    respectfulness alone. *)

Example candidate_inverse_rewriting (x y z : M) (H : x ≈S y)
  : i x ⋅ z ≈S i y ⋅ z.
Proof. rewrite H. reflexivity. Qed.

End CandidateRespectfulness.

(** ** Competing Choices and Observable Law Witnesses

    The indiscrete bool-valued equality permits distinct native inverse
    operations and law tokens on the same monoid. Algebraic equivalence
    does not identify these computational selections. *)

Program Definition TokenS
  : SetC
  := MakeSetC bool
    {|set_equiv _ _ := bool
    |}.
Next Obligation. split; repeat intro; exact true. Defined.

Program Definition TokenMagma
  : Magma
  := MakeMagma TokenS
    {|mul _ _ := false; mul_proper := _|}.
Next Obligation. repeat intro; exact true. Defined.

Program Definition TokenSemigroup
  : Semigroup
  := let M := TokenMagma in
     SemigroupOfMagma M
       {|mul_assoc _ _ _ := true|}.

Program Definition TokenHasUnit
  : @HasUnit TokenSemigroup (Semigroup_hasMagma TokenSemigroup)
  :=
  {|mul_unit := false
  ; isUnit :=
      {|mul_unit_l _ := true
      ; mul_unit_r _ := true
      |}
  |}.

Definition TokenMonoid
  : Monoid
  := MonoidOfSemigroup TokenSemigroup TokenHasUnit.

Program Definition TokenExtension (e t : bool)
  : HasInv TokenMonoid
  :=
  {|inv _ := e
  ; isInv :=
    {|mul_inv_l _ := t
    ; mul_inv_r _ := negb t
    |}
  |}.

Definition FalseExtension
  : HasInv TokenMonoid
  := TokenExtension false false.

Definition TrueExtension
  : HasInv TokenMonoid
  := TokenExtension true true.

Local Existing Instance FalseExtension.
Local Existing Instance TrueExtension.

Definition FirstGroup
  : Group
  := GroupOfMonoid TokenMonoid FalseExtension.

Definition SecondGroup
  : Group
  := GroupOfMonoid TokenMonoid TrueExtension.

Example stored_parent
  : GroupToMonoid FirstGroup = TokenMonoid.
Proof. reflexivity. Qed.

Example stored_extension
  : Group_hasInv FirstGroup = FalseExtension.
Proof. reflexivity. Qed.

Example stored_units
  : (@mul_unit _ _ (Monoid_hasUnit FirstGroup),
     @mul_unit _ _ (Monoid_hasUnit SecondGroup))
    = (false, false).
Proof. reflexivity. Qed.

Example stored_inverses
  : (@inv _ _ _ (Group_hasInv FirstGroup) true,
     @inv _ _ _ (Group_hasInv SecondGroup) true)
    = (false, true).
Proof. reflexivity. Qed.

(** Shared notation keeps the explicitly typed group's inverse even when
    another extension on the same parent is available to instance search. *)

Example notation_stored_inverses
  : ((true : FirstGroup)⁻¹, (true : SecondGroup)⁻¹) = (false, true).
Proof. reflexivity. Qed.

Example stored_left_tokens
  : (@mul_inv_l _ _ _ _
       (@isInv _ _ _ (Group_hasInv FirstGroup)) true,
     @mul_inv_l _ _ _ _
       (@isInv _ _ _ (Group_hasInv SecondGroup)) true)
    = (false, true).
Proof. reflexivity. Qed.

Example stored_right_tokens
  : (@mul_inv_r _ _ _ _
       (@isInv _ _ _ (Group_hasInv FirstGroup)) false,
     @mul_inv_r _ _ _ _
       (@isInv _ _ _ (Group_hasInv SecondGroup)) false)
    = (true, false).
Proof. reflexivity. Qed.

(** The actual one-object groupoid keeps the selected inverse and laws. *)

Example groupoid_inverse_uses_stored_choices
  : let i := @gpd_iso B(FirstGroup) _ tt tt true in
    let j := @gpd_iso B(SecondGroup) _ tt tt true in
    ((i.1, i.2), (j.1, j.2))
    = ((false, (false, true)), (true, (true, false))).
Proof. reflexivity. Qed.

Example candidate_inverses_agree
  : @inv _ _ _ (Group_hasInv FirstGroup)
    ≈f @inv _ _ _ (Group_hasInv SecondGroup).
Proof.
  exact (inv_candidates_equiv TokenMonoid _ _
    (@isInv TokenMonoid _ _ FalseExtension)
    (@isInv TokenMonoid _ _ TrueExtension)).
Qed.

Fail Definition native_inverses_equal
  : @inv _ _ _ (Group_hasInv FirstGroup) true
    = @inv _ _ _ (Group_hasInv SecondGroup) true
  := eq_refl.

Fail Definition native_left_tokens_equal
  : @mul_inv_l _ _ _ _ (@isInv _ _ _ (Group_hasInv FirstGroup)) true
    = @mul_inv_l _ _ _ _ (@isInv _ _ _ (Group_hasInv SecondGroup)) true
  := eq_refl.

(** ** Strict Independent Levels

    Both carrier/equality orders and a larger law bound remain available;
    coercion to the parent recovers exactly its supplied setoid. *)

Section StrictUniverses.
Universes u p l.
Constraint u < p, p < l.
Context (MA : Monoid@{u p l}) (MB : Monoid@{p u l}).
Context (HA : HasInv MA) (HB : HasInv MB).

Definition low_carrier_group
  : Group@{u p l}
  := GroupOfMonoid MA HA.

Definition low_equality_group
  : Group@{p u l}
  := GroupOfMonoid MB HB.

Example low_carrier_view
  : (low_carrier_group : SetC@{u p}) = (MA : SetC@{u p}).
Proof. reflexivity. Qed.

Example low_equality_view
  : (low_equality_group : SetC@{p u}) = (MB : SetC@{p u}).
Proof. reflexivity. Qed.

End StrictUniverses.

(** ** Abelian Group Views

    Both paths retain the same monoid, including its law witnesses.
    The Boolean model keeps its computation through the packed operations. *)

Example ab_group_shared_monoid (A : AbGroup)
  : GroupToMonoid (AbGroupToGroup A) = CommMonoidToMonoid (AbGroupToCommMonoid A)
  := eq_refl.

Local Open Scope additive_scope.

Example ab_group_addition (A : AbGroup) (x y : A)
  : x + y = x ⋅ y := eq_refl.

Example ab_group_negative (A : AbGroup) (x : A)
  : - x = x⁻¹ := eq_refl.

Example ab_group_repack (A : AbGroup)
  : AbGroupOfHasAbGroup A = A
  := eq_refl.

(** The relative interface alone determines all three operations. *)

Section FixedAbGroup.
Context {S : SetC} `{A : !HasAbGroup S} (x y : S).

Example fixed_sum : x + y = @mul S (HasAbGroup_hasMagma A) x y
  := eq_refl.

Example fixed_zero : (0 : S) = @mul_unit S _ (HasAbGroup_hasUnit A)
  := eq_refl.

Example fixed_neg : - x = @inv S _ _ (@HasAbGroup_hasInv _ A) x
  := eq_refl.

Example fixed_cancel (H : x ≈S y) : - x + y ≈S 0.
Proof. rewrite H, mul_inv_l. reflexivity. Qed.

End FixedAbGroup.

(** The sum and product expose only their respective magma views.
    Pin the group on the result before taking its inverse. *)

Example bool_ab_group_sum_neg
  : - ((true : BoolS_AbGroup) + true : BoolS_AbGroup) = false
  := eq_refl.

Example bool_ab_group_product_inverse
  : ((true : BoolS_AbGroup) ⋅ true : BoolS_AbGroup)⁻¹ = false
  := eq_refl.
