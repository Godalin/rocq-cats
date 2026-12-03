From Cats Require Import Instance.Bool.CocyclePairDecomposition Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition R := BoolPairEndDecode ((false,true),(true,true)).
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example native_transient : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairTransientN N 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example cycle_no_transient : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairTransientN R 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example original_sum_computes : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairSumN R R 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example actual_square := bool_pair_transient_square_zero N.
Example actual_annihilate_l := bool_pair_stable_transient_annihilate_l R.
Example actual_annihilate_r := bool_pair_stable_transient_annihilate_r R.
Fail Definition cannot_discard_transient : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairTransientN N 2 Triangle) = (false,false) := eq_refl.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (E : a ≈N b).
Example actual_rewrite : BoolPairSumN a (BoolPairStableCoreN a) ≈N BoolPairSumN b (BoolPairStableCoreN a).
Proof. setoid_rewrite E. reflexivity. Qed.
Example original_reconstruction : BoolPairSumN (BoolPairStableCoreN a) (BoolPairTransientN a) ≈N a.
Proof. setoid_rewrite (bool_pair_stable_transient_reconstruct a). reflexivity. Qed.
Example native_selected_data : BoolPairTransientN a = BoolPairSumN a (BoolPairStableCoreN a).
Proof. reflexivity. Qed.
End Unknown.
