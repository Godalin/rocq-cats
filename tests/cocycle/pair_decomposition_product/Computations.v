From Cats Require Import Instance.Bool.CocyclePairDecompositionProduct Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition I := BoolPairEndDecode BoolPairEndId.
Definition S := BoolPairEndDecode ((true,false),(true,true)).
Definition Commute : (N ∘Nv I) ≈N (I ∘Nv N).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Definition AddCommute : (S ∘Nv I) ≈N (I ∘Nv S).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example actual_core_product := bool_pair_stable_core_comp N I Commute.
Example actual_mixed_terms := bool_pair_transient_comp N I Commute.
Example actual_transient_zero := bool_pair_transient_product_zero N I Commute.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example native_product_transient : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairTransientN (N ∘Nv I) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example native_mixed_terms : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairSumN (BoolPairStableCoreN N ∘Nv BoolPairTransientN I)
 (BoolPairTransientN N ∘Nv BoolPairStableCoreN I) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example core_of_sum_zero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableCoreN (BoolPairSumN S I) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example sum_of_cores_nonzero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairSumN (BoolPairStableCoreN S) (BoolPairStableCoreN I) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example core_not_additive_even_for_commuting_maps : ¬
 (BoolPairStableCoreN (BoolPairSumN S I) ≈N BoolPairSumN (BoolPairStableCoreN S) (BoolPairStableCoreN I)).
Proof.
 intro E. pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
 _ _ (E 2 Triangle)) as [Q _]. discriminate Q.
Qed.
Section GivenMaps.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (H : (a ∘Nv b) ≈N (b ∘Nv a)).
Example actual_rewrite : BoolPairTransientN (a ∘Nv b) ≈N
 BoolPairSumN (BoolPairStableCoreN a ∘Nv BoolPairTransientN b)
 (BoolPairTransientN a ∘Nv BoolPairStableCoreN b).
Proof. setoid_rewrite (bool_pair_transient_comp a b H). reflexivity. Qed.
End GivenMaps.
