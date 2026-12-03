From Cats Require Import Instance.Bool.CocyclePairDynamics Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition R := BoolPairEndDecode ((false,true),(true,true)).
Definition P := BoolPairEndDecode BoolPairEndProjection.
Example nilpotent_stable_part : BoolPairStableProjectorN N ≈N BoolPairEndDecode BoolPairEndZero.
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example invertible_stable_part : BoolPairStableProjectorN R ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example projection_stable_part : BoolPairStableProjectorN P ≈N P.
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example native_zero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableProjectorN N 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example native_identity : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableProjectorN R 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Fail Definition cannot_start_at_one : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairIterateN N 7 2 Triangle) = (true,false) := eq_refl.
Example first_step_nonzero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairIterateN N 1 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (E : a ≈N b) (n : nat).
Example unknown_period := bool_pair_iterate_period a n.
Example actual_rewrite : BoolPairIterateN a n ≈N BoolPairIterateN b n.
Proof. setoid_rewrite E. reflexivity. Qed.
Example projector_rewrite : (BoolPairStableProjectorN a ∘Nv BoolPairStableProjectorN a) ≈N BoolPairStableProjectorN a.
Proof. setoid_rewrite (bool_pair_stable_projector_idempotent a). reflexivity. Qed.
Example native_original : BoolPairStableProjectorN a = BoolPairIterateN a 6.
Proof. reflexivity. Qed.
End Unknown.
