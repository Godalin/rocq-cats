From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Pullback
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Gluing.ProjectionCCC
  STLC.Gluing.Interpretation.
From Cats.Set.Category Require Import
  Core
  Exponential
  CCC.
From CatsTests.gluing Require Import Gluing GluingChangeExponential GluingChangeCCC.

(** * The Actual Reader Gluing Projection *)

Section ReaderProjection.
Local Existing Instance SetCat_HasExponential.
Definition ReaderProjectionCCCF
  := GluingRightCCCF SetCat_CCC ExpChangeReaderF
      exp_change_reader_products ReaderSourcePullbacks.

Example reader_projection_comparison
  : fct_exp_cmp ReaderProjectionCCCF ExpChangeProbe ExpChangeProbe ≈ id.
Proof. apply gluing_right_exp_cmp. Qed.

Example reader_projection_inverse_computes
  : (fct_exp (PreservesExp := CCCFct_preservesExp ReaderProjectionCCCF)
      ExpChangeProbe ExpChangeProbe).1 gluing_toggle (3%nat, false) = (3%nat, true)
  := eq_refl.

Example reader_projection_inverse_token
  : snd (func_proper
      (fct_exp (PreservesExp := CCCFct_preservesExp ReaderProjectionCCCF)
        ExpChangeProbe ExpChangeProbe).1
      gluing_toggle gluing_toggle (λ x, (eq_refl, true)) (3%nat, false)) = true
  := eq_refl.
End ReaderProjection.

(** ** Strict Independent Category Bounds

    Keep the chosen base CCC and the left category at independent levels. *)

Section ProjectionBounds.
Universes o h e l od hd ed ld.
Constraint h < e, e < o, o < l, l < ed, ed < hd, hd < od, od < ld.
Context (C : CCC@{o h e l l}) {D : Cat@{od hd ed ld ld}} (F : Fct C D).
Context {PD : HasProduct D} {ED : HasExponential PD}.
Context (preserves : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D, ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y) (gluing_exp_base F preserves X Y) E p q).
Definition independent_projection := GluingRightCCCF C F preserves pullbacks.
Definition independent_projection_comparison := gluing_right_exp_cmp C F preserves pullbacks.
Example independent_selected_inverse (X Y : Gluing F)
  : (fct_exp (PreservesExp := CCCFct_preservesExp independent_projection) X Y).1 = id
  := eq_refl.
Context {Signature : Type}
    (I : Signature → Ob (Gluing_CCC F preserves pullbacks)).
Definition independent_interpretation_universal
  := gluing_interpretation_base_universal C F preserves pullbacks I.
End ProjectionBounds.

(** ** Reversed Strict Bounds

    Reverse the category and Hom/equality orders for the same projection. *)

Section ReversedProjectionBounds.
Universes o h e l od hd ed ld.
Constraint hd < ed, ed < od, od < ld, ld < e, e < h, h < o, o < l.
Context (C : CCC@{o h e l l}) {D : Cat@{od hd ed ld ld}} (F : Fct C D).
Context {PD : HasProduct D} {ED : HasExponential PD}.
Context (preserves : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D, ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y) (gluing_exp_base F preserves X Y) E p q).
Definition reversed_projection := GluingRightCCCF C F preserves pullbacks.
Definition reversed_projection_comparison := gluing_right_exp_cmp C F preserves pullbacks.
Example reversed_selected_inverse (X Y : Gluing F)
  : (fct_exp (PreservesExp := CCCFct_preservesExp reversed_projection) X Y).1 = id
  := eq_refl.
Context {Signature : Type}
    (I : Signature → Ob (Gluing_CCC F preserves pullbacks)).
Definition reversed_interpretation_universal
  := gluing_interpretation_base_universal C F preserves pullbacks I.
End ReversedProjectionBounds.
