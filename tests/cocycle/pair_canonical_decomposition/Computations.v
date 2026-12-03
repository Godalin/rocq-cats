From Cats Require Import Instance.Bool.CocyclePairCanonicalDecomposition Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition Z := BoolPairEndDecode BoolPairEndZero.
Definition H := BoolPairEndDecode ((false,false),(false,true)).
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition Boundary : (H ∘Nv N) ≈N (Z ∘Nv H).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example actual_intertwine := bool_pair_transient_intertwine N Z H Boundary.
Example actual_postcompose := bool_pair_sum_postcompose N Z H.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example native_source_path : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((H ∘Nv BoolPairTransientN N) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example native_target_path : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((BoolPairTransientN Z ∘Nv H) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Fail Definition arbitrary_map_is_not_enough : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((P ∘Nv BoolPairTransientN N) 2 Triangle) = (false,false) := eq_refl.
Section GivenCandidates.
Context (a s t : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (E : BoolPairSumN s t ≈N a) (S : BoolPairStableCoreN s ≈N s)
 (N0 : (t ∘Nv t) ≈N BoolPairEndDecode BoolPairEndZero)
 (L : (s ∘Nv t) ≈N BoolPairEndDecode BoolPairEndZero)
 (R : (t ∘Nv s) ≈N BoolPairEndDecode BoolPairEndZero).
Example supplied_stable_part : s ≈N BoolPairStableCoreN a.
Proof. exact (fst (bool_pair_decomposition_unique a s t E S N0 L R)). Qed.
Example actual_candidate_rewrite : t ≈N BoolPairTransientN a.
Proof. setoid_rewrite (snd (bool_pair_decomposition_unique a s t E S N0 L R)). reflexivity. Qed.
End GivenCandidates.
Section OriginalCandidates.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Example original_witnesses := bool_pair_decomposition_unique a (BoolPairStableCoreN a) (BoolPairTransientN a)
 (bool_pair_stable_transient_reconstruct a) (bool_pair_stable_core_idempotent a)
 (bool_pair_transient_square_zero a) (bool_pair_stable_transient_annihilate_l a)
 (bool_pair_stable_transient_annihilate_r a).
End OriginalCandidates.
