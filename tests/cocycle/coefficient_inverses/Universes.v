From Cats Require Import Instance.Set.Simplicial.Cocycle.CoefficientInverses.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (H : is_cocycle_homotopy_equiv a).
Definition inverse_coefficients : Fct B(N) B(M) := CocycleInverseCoefficientF a H.
Definition left_inverse_action := cocycle_inverse_coefficient_l a H.
Definition right_inverse_action := cocycle_inverse_coefficient_r a H.
Context (F : Fct B(M) B(N)) (G : Fct B(N) B(M))
    (L : ∀ x : M, @fmap _ _ G tt tt (@fmap _ _ F tt tt x) ≈S x)
    (R : ∀ x : N, @fmap _ _ F tt tt (@fmap _ _ G tt tt x) ≈S x).
Definition chosen_model_inverse
  : is_cocycle_homotopy_equiv
      (CocycleCoefficientN F : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  := cocycle_coefficient_inverse_homotopy_equiv F G L R.
Example chosen_inverse_is_preserved
  : chosen_model_inverse.1 = CocycleCoefficientN G.
Proof. reflexivity. Qed.
End IndependentSizes.
