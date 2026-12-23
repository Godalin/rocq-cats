From Cats.Set.Simplicial Require Import Cocycle.CoefficientInverses.
From Cats Require Import Data.Bool.CocycleEquivalences.

Definition IdentityCoefficientF : Fct B(BoolS_Monoid) B(BoolS_Monoid) := IdF.
Definition IdentityAction (x : BoolS_Monoid)
  : @fmap _ _ IdentityCoefficientF tt tt
      (@fmap _ _ IdentityCoefficientF tt tt x) ≈S x := eq_refl.
Definition SelectedCoefficientEquivalence
  := @cocycle_coefficient_inverse_homotopy_equiv _ _
    IdentityCoefficientF IdentityCoefficientF IdentityAction IdentityAction.

Example coefficient_inverse_preserved
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (SelectedCoefficientEquivalence.1 2 bool_cocycle_triangle) = true.
Proof. reflexivity. Qed.

Example recovered_inverse_computes
  : @fmap _ _ (CocycleInverseCoefficientF _ SelectedCoefficientEquivalence)
      tt tt true = true.
Proof. reflexivity. Qed.

Example recovered_left_law (x : BoolS_Monoid)
  : @fmap _ _ (CocycleInverseCoefficientF _ SelectedCoefficientEquivalence) tt tt
      (@fmap _ _ (CocycleRecoveredF (CocycleCoefficientN IdentityCoefficientF : BoolCocycleModel ⇒ BoolCocycleModel)) tt tt x) ≈S x.
Proof. apply cocycle_inverse_coefficient_l. Qed.

Example inverse_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (HomotopyToHom (fst SelectedCoefficientEquivalence.2) 2
        (bool_cocycle_triangle, t)) = true.
Proof. reflexivity. Qed.
