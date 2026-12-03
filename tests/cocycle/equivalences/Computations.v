From Cats Require Import Instance.Bool.CocycleEquivalences.

Definition PresentedIdentity : BoolCocycleModel ⇒ BoolCocycleModel := IdN ∘Nv IdN.
Definition SelectedIso := bool_cocycle_iso_of_true PresentedIdentity eq_refl.
Definition SelectedEquivalence := bool_cocycle_homotopy_equiv_of_true PresentedIdentity eq_refl.

Example identity_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (SelectedIso.1 2 bool_cocycle_triangle) = true.
Proof. reflexivity. Qed.

Example homotopy_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (SelectedEquivalence.1 2 bool_cocycle_triangle) = true.
Proof. reflexivity. Qed.

Example left_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (HomotopyToHom (fst SelectedEquivalence.2) 2 (bool_cocycle_triangle, t)) = true.
Proof. reflexivity. Qed.

Example right_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (HomotopyToHom (snd SelectedEquivalence.2) 2 (bool_cocycle_triangle, t)) = true.
Proof. reflexivity. Qed.

Definition RestoredIso := cocycle_homotopy_equiv_is_iso PresentedIdentity SelectedEquivalence.

Example restored_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (RestoredIso.1 2 bool_cocycle_triangle) = true.
Proof. reflexivity. Qed.

Definition collapse_has_no_natural_inverse
  : ¬ @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ BoolCocycleCollapseN
  := bool_cocycle_collapse_not_iso.

Definition collapse_has_no_homotopy_inverse
  : ¬ is_cocycle_homotopy_equiv BoolCocycleCollapseN
  := bool_cocycle_collapse_not_homotopy_equiv.
