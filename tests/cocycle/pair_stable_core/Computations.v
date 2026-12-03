From Cats Require Import Instance.Bool.CocyclePairStableCore Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition R := BoolPairEndDecode ((false,true),(true,true)).
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Definition Generator := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example nilpotent_core_zero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableCoreN N 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example original_transient_nonzero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (N 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example cycle_core : BoolPairStableCoreN R ≈N R.
Proof.
 apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableCoreN.
 rewrite bool_pair_iterate_encode. reflexivity.
Qed.
Example native_cycle_core : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableCoreN R 2 Generator) = (false,true).
Proof. reflexivity. Qed.
Example core_map_need_not_be_idempotent : ¬ ((BoolPairStableCoreN R ∘Nv BoolPairStableCoreN R) ≈N BoolPairStableCoreN R).
Proof.
 rewrite cycle_core. intro E.
 pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
 _ _ (E 2 Generator)) as [Q _]. discriminate Q.
Qed.
Example nilpotent_not_fixed : ¬ (BoolPairStableCoreN N ≈N N).
Proof.
 intro E. pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
 _ _ (E 2 Triangle)) as [Q _]. discriminate Q.
Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (E : a ≈N b).
Example actual_rewrite : BoolPairStableCoreN a ≈N BoolPairStableCoreN b.
Proof. setoid_rewrite E. reflexivity. Qed.
Example normalization_rewrite : BoolPairStableCoreN (BoolPairStableCoreN a) ≈N BoolPairStableCoreN a.
Proof. setoid_rewrite (bool_pair_stable_core_idempotent a). reflexivity. Qed.
Example native_original : BoolPairStableCoreN a = BoolPairIterateN a 7.
Proof. reflexivity. Qed.
Example exact_fixed_criterion := bool_pair_stable_core_fixed_iff a.
End Unknown.
