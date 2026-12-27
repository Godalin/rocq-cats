From Cats Require Import
  Algebra.Linear.Presentation
  Algebra.Linear.Product
  Algebra.Linear.Restriction
  Cat.Functor.Additive
  Data.Bool.Field.

Local Open Scope ring_scope.
Local Open Scope linear_scope.

(** The additive view retains the chosen product and computes
    the copairing by adding the two coordinate values. *)

Section DirectSum.
Local Open Scope additive_scope.
Context {R : Ring} (V W U : LModule R).

Example direct_sum_object
  : @Coprod (ModuleAdditiveCat R) _ V W = ProdModule V W
  := eq_refl.

Example direct_sum_map (f : LinearMap V U) (g : LinearMap W U)
    (x : V) (y : W)
  : @copair (ModuleCat R) _ V W U f g (x, y) = f x + g y
  := eq_refl.

End DirectSum.

(** The two image cones compute even when the proofs of the
    biproduct equations and additivity are opaque. *)

Section ForgetDirectSum.
#[local]
Open Scope additive_scope.
Context {R : Ring} (V W : LModule R) (X : AbGroup).

Let cart
  : IsCartF (ModuleForgetF R)
  := fst (additive_iff_cart (ModuleForgetF R)) _.

Let dual
  : PreservesProduct ((ModuleForgetF R)^opF)
  := fst (additive_iff_coproduct (ModuleForgetF R)) _.

Example image_pair_computes
    (f : MonoidMap X V) (g : MonoidMap X W) (x : X)
  : (@fct_product _ _ _ _ (IsCartF_preservesProduct cart)
      V W X f g).1 x = (f x + 0, 0 + g x)
  := eq_refl.

Example image_copair_computes
    (f : MonoidMap V X) (g : MonoidMap W X) (x : V) (y : W)
  : (@fct_product _ _ _ _ dual V W X f g).1 (x, y)
    = f (x + 0) + g (0 + y)
  := eq_refl.

End ForgetDirectSum.

Section SeparateSizes.
Local Open Scope additive_scope.
Universes u e l v p k s t.
Constraint e < u, u < l, l < p, p < v, v < k, k < s, s < t.
Context (R : Ring@{u e l}) (V : LModule@{u e l v p k s t} R).
Context (a b : R) (x y : V).

Example scale_rewrite (E : a ≈S b) (H : x ≈S y)
  : a • x ≈S b • y.
Proof. rewrite E, H. reflexivity. Qed.

Example zero_vector : a • (0 : V) ≈S 0.
Proof. apply scale_zero_r. Qed.

(** The scalar and vector use different zeros even under the same
    ambient additive notation. The scopes cover nested subterms. *)

Example mixed_action
  : (a + 0) • (x + (0 : V))
    = (@bop R (Ring_hasAdd R) a (@bop_unit R _ (Ring_hasZero R)))
        • (@bop V (AbGroup_hasMagma V) x
             (@bop_unit V _ (AbGroup_hasUnit V)))
  := eq_refl.

Example mixed_sums : (a + b) • x ≈S a • x + b • x.
Proof. exact (scale_add a b x). Qed.

(** A fixed scalar acts additively, but need not commute
    with the action of every other scalar. *)

Example scale_computes
  : (scale_resp a : MonoidMap V V) x = a • x
  := eq_refl.

Timeout 3 Fail Definition scale_linear
  : LinearMap V V
  := scale_resp a.

Example orbit_computes : orbit_linear V x a = a • x := eq_refl.

Example recover_scale
  : @scale R _ (LModule_hasScalarAction R
      (ModuleOfRepresentation (ModuleRepresentation V))) a x = a • x
  := eq_refl.

Example recover_linear (f : LinearMap V V)
  : LinearN f tt x = f x
  := eq_refl.

Example linear_sign (f : LinearMap V V)
  : f (- x + 0) ≈S - (f x) + 0.
Proof.
  rewrite linear_map_add, linear_map_neg, linear_map_zero.
  reflexivity.
Qed.

(** The defaults agree with the chosen categorical operations. *)

Example linear_addition
  : (ltac:(typeclasses eauto)
      : HasAbGroup (@HomSet (ModuleCat R) V V))
    = @hom_add_group (ModuleCat R) _ V V
  := eq_refl.

Example additive_maps
  : (ltac:(typeclasses eauto) : HasAbGroup (@HomSet AbGroupCat V V))
    = @hom_add_group AbGroupCat _ V V
  := eq_refl.

Example module_product
  : @Prod (ModuleCat R) _ V V = ProdModule V V
  := eq_refl.

End SeparateSizes.

Section LargerScalars.
Local Open Scope additive_scope.
Universes u e l v p k s t.
Constraint v < p, p < k, k < u, u < e, e < l, l < s, s < t.
Context (R : Ring@{u e l}) (V : LModule@{u e l v p k s t} R).

Example scale_sign (a : R) (x : V) : (- a) • x ≈S - (a • x).
Proof. apply scale_neg_l. Qed.

End LargerScalars.

(** Restriction only changes which scalars act. The two rings and
    the vector group have independent sizes. *)

Section Restriction.
Universes u e l v p k w q m.
Constraint e < u, u < l, l < p, p < v, v < k, k < q, q < w, w < m.
Context {R : Ring@{u e l}} {S : Ring@{v p k}} (f : RingMap R S).
Context (V W : LModule@{v p k w q m _ _} S).

Example restriction_finite_products
  : IsCartF (RestrictScalarsF f)
  := fst (additive_iff_cart (RestrictScalarsF f)) _.

Example restriction_finite_coproducts
  : IsCartF ((RestrictScalarsF f)^opF)
  := fst (additive_iff_finite_coproducts (RestrictScalarsF f)) _.

Example restricted_action (a : R) (x : V)
  : @scale R (RestrictScalars f V) _ a x = f a • x
  := eq_refl.

Example restricted_map (g : LinearMap V W) (x : V)
  : fmap (RestrictScalarsF f) g x = g x
  := eq_refl.

Example regular_map (a : R)
  : RingMapLinear f a = f a
  := eq_refl.

Context (onto : ∀ b : S, ∃ a : R, f a ≈S b).

Example full_lift_computes
    (g : LinearMap (RestrictScalars f V) (RestrictScalars f W))
    (x : V)
  : (fst (RestrictScalarsF_fully_faithful f onto) V W g).1 x
    = g x
  := eq_refl.

Context (U : LModule@{u e l w q m _ _} R)
  (H : kernel_acts_trivially f U).

Example descended_action (b : S) (x : U)
  : b • (x : DescendScalars f onto U H) = (onto b).1 • x
  := eq_refl.

Example descent_comparison (x : U)
  : (fst (RestrictScalarsF_essential_image f onto U) H).2.1 x = x
  := eq_refl.

End Restriction.

Section Regular.
Context (K : Field) (V : VectorSpace K) (x y : V).

Example cancel_selected (a : K) (h : nonzero a) (H : a • x ≈S a • y)
  : x ≈S y.
Proof. exact (scale_cancel a h x y H). Qed.

Example eval_computes (f : LinearMap (SelfSpace K) V)
  : (eval_one_iso V).1 f = f (1 : K)
  := eq_refl.

Example orbit_inverse (a : K)
  : (eval_one_iso V).2.1 x a = a • x
  := eq_refl.

End Regular.

Example boolean_scale (a : BoolField) (x : SelfSpace BoolField)
  : a • x = andb a x
  := eq_refl.

(** The chosen linear product and the endomorphism ring must
    compute in composition order, including after the round trip. *)

Definition matrices := PlaneEndRing BoolField.

Example first_after_second
  : (copy_fst BoolField ⋅ copy_snd BoolField) (true, false)
    = (false, false)
  := eq_refl.

Example second_after_first
  : (copy_snd BoolField ⋅ copy_fst BoolField) (true, false)
    = (true, true)
  := eq_refl.

Example matrix_sum
  : (copy_fst BoolField + copy_snd BoolField) (true, false)
    = (true, true)
  := eq_refl.

Example matrix_roundtrip
  : ring_one_obj_iso.1 matrices
      (copy_fst BoolField ⋅ copy_snd BoolField)
    ≈S copy_fst BoolField ⋅ copy_snd BoolField.
Proof. intro v. destruct v. split; reflexivity. Qed.

Example matrix_composition_not_commutative
  : ¬ (∀ f g : Hom[ModuleCat BoolField]
          (Plane BoolField) (Plane BoolField),
        f ∘ g ≈ g ∘ f).
Proof. intro H. apply (plane_noncomm BoolField). apply H. Qed.

Example matrix_ring_not_commutative
  : ¬ @IsCommMagma matrices (Ring_hasMul matrices).
Proof.
  intro H. apply matrix_composition_not_commutative.
  exact (fst (end_ring_comm (C := ModuleCat BoolField)
                (Plane BoolField)) H).
Qed.

Section HomAction.
Context {C : PreadditiveCat} {W X Y : C} (f : Hom W X) (g : Hom X Y).

Example pre_computes
  : hom_module_pre f g = g ∘ f
  := eq_refl.

Example post_additive
  : (g _* : MonoidMap (HomGroup W X) (HomGroup W Y)) f
    = g ∘ f
  := eq_refl.

Example post_computes (a : EndRing C Y) (x : HomModule X Y)
  : a • x = a ∘ x
  := eq_refl.

End HomAction.
