From Cats Require Import Instance.Bool.CocycleSwap.

Definition PairTriangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true, false).

Example selected_reverse_is_swap : bool_pair_swap_equivalence.1 = BoolPairSwapN.
Proof. reflexivity. Qed.

Example reverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (bool_pair_swap_equivalence.1 2 PairTriangle) = (false, true).
Proof. reflexivity. Qed.

Example left_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (fst bool_pair_swap_equivalence.2) 2 (PairTriangle, t))
      = (true, false).
Proof. reflexivity. Qed.

Definition CriterionEquivalence := cocycle_inverse_of_actions BoolPairSwapN BoolPairSwapN
  (cocycle_inverse_coefficient_l BoolPairSwapN bool_pair_swap_equivalence)
  (cocycle_inverse_coefficient_r BoolPairSwapN bool_pair_swap_equivalence).

Example criterion_keeps_actual_reverse : CriterionEquivalence.1 = BoolPairSwapN.
Proof. reflexivity. Qed.

Example criterion_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (snd CriterionEquivalence.2) 2 (PairTriangle, t)) = (true, false).
Proof. reflexivity. Qed.

Definition distinct_generated_classes := bool_pair_swap_not_homotopic.
