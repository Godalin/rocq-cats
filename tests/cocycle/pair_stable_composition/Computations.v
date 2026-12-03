From Cats Require Import Instance.Bool.CocyclePairStableComposition Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode BoolPairEndProjection.
Definition B := BoolPairEndDecode ((false,false),(false,true)).
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition M := BoolPairEndDecode ((false,true),(false,false)).
Definition Commute : (A ∘Nv B) ≈N (B ∘Nv A).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example inverse_composition := bool_pair_stable_inverse_comp A B Commute.
Example projector_composition := bool_pair_stable_projector_comp A B Commute.
Example inverse_commutes := bool_pair_stable_inverse_commute A B Commute.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example noncommuting_product_inverse : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableInverseN (N ∘Nv M) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example reversed_inverse_product : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((BoolPairStableInverseN M ∘Nv BoolPairStableInverseN N) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example commutation_required : ¬ (BoolPairStableInverseN (N ∘Nv M) ≈N
 (BoolPairStableInverseN M ∘Nv BoolPairStableInverseN N)).
Proof.
 intro E. pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
 _ _ (E 2 Triangle)) as [Q _]. discriminate Q.
Qed.
Example projector_commutation_required : ¬ (BoolPairStableProjectorN (N ∘Nv M) ≈N
 (BoolPairStableProjectorN N ∘Nv BoolPairStableProjectorN M)).
Proof.
 intro E. pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
 _ _ (E 2 Triangle)) as [Q _]. discriminate Q.
Qed.
Example actual_rewrite : BoolPairStableInverseN (A ∘Nv B) ≈N
 (BoolPairStableInverseN B ∘Nv BoolPairStableInverseN A).
Proof. setoid_rewrite (bool_pair_stable_inverse_comp A B Commute). reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (H : (a ∘Nv b) ≈N (b ∘Nv a)).
Example unknown_inverse := bool_pair_stable_inverse_comp a b H.
Example unknown_projector := bool_pair_stable_projector_comp a b H.
End Unknown.
