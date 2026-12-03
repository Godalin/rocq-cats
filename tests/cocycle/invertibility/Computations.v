From Cats Require Import Instance.Bool.CocycleInvertibility Instance.Bool.CocycleEquivalences.
Definition Triangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true, false).
Definition RecoveredInverse := CocycleFullInverseF BoolPairSwapF bool_pair_swap_fully_faithful.
Example full_preimage_computes
  : (fst bool_pair_swap_fully_faithful tt tt (true, false)).1 = (false, true).
Proof. reflexivity. Qed.
Example inverse_action_computes
  : @fmap _ _ RecoveredInverse tt tt (true, false) = (false, true).
Proof. reflexivity. Qed.
Example chosen_model_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (bool_pair_swap_from_fullness.1 2 Triangle) = (false, true).
Proof. reflexivity. Qed.
Example chosen_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (fst bool_pair_swap_from_fullness.2) 2 (Triangle, t)) = (true, false).
Proof. reflexivity. Qed.
Definition collapse_coefficient_failure := bool_collapse_not_fully_faithful.
Definition collapse_recovered_failure := bool_collapse_recovery_not_fully_faithful.

Example chosen_right_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (snd bool_pair_swap_from_fullness.2) 2 (Triangle, t)) = (true, false).
Proof. reflexivity. Qed.
