From Cats.Set.Simplicial Require Import Cocycle.AutomorphismImage.
From Cats Require Import Algebra.Group.Core.
Local Open Scope algebra_scope.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (F : Fct B(M) B(M)) (H : is_fully_faithful F).
Definition LargeGroup := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Definition selected_aut : LargeGroup := CocycleAutOfCoefficients M F H.
Example same_forward : selected_aut.1 = CocycleCoefficientN F.
Proof. reflexivity. Qed.
Example same_inverse : (selected_aut⁻¹).1 = CocycleCoefficientN (CocycleFullInverseF F H).
Proof. reflexivity. Qed.
Definition low_image_criterion
  : is_fully_faithful F ↔
      (∃ f : CocycleAutGroup@{h e l u o _ _ _ _ _ _ _ _ _ _ _ _ _ _} M,
        ∀ x : M, @fmap _ _ (CocycleAutActionF M) tt tt f x ≈S @fmap _ _ F tt tt x)
  := cocycle_aut_action_image_iff M F.
Example independent_fullness_choices (K : is_fully_faithful F)
  : selected_aut ≈S (CocycleAutOfCoefficients M F K : LargeGroup).
Proof. apply cocycle_aut_coefficients_eq. intro x. reflexivity. Qed.
Context (g : LargeGroup) (E : ∀ x : M,
  @fmap _ _ (CocycleAutActionF M) tt tt g x ≈S @fmap _ _ F tt tt x).
Definition represented_fullness := cocycle_action_image_fully_faithful M F (g; E).
Example same_inverse_preimage (x : M)
  : (fst represented_fullness tt tt x).1 = @fmap _ _ (CocycleAutActionF M) tt tt g⁻¹ x.
Proof. reflexivity. Qed.
Context (N : Monoid@{e h l}) (K : Fct B(N) B(N)).
Definition reverse_native_image
  : is_fully_faithful K ↔
      (∃ f : CocycleAutGroup@{e h l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} N,
        ∀ x : N, @fmap _ _ (CocycleAutActionF N) tt tt f x ≈S @fmap _ _ K tt tt x)
  := cocycle_aut_action_image_iff N K.
End IndependentSizes.
