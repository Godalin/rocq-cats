From Cats Require Import Instance.Bool.CocyclePairIntertwining Instance.Bool.CocycleModel
 Cat.Iteration Cat.Core Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode ((false,false),(false,true)).
Definition B := BoolPairEndDecode BoolPairEndProjection.
Definition H := BoolPairEndDecode BoolPairNilpotentCode.
Definition Boundary : (H ∘Nv A) ≈N (B ∘Nv H).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example actual_n n := bool_pair_iterate_intertwine A B H Boundary n.
Example actual_six := bool_pair_stable_projector_intertwine A B H Boundary.
Example actual_five := bool_pair_stable_inverse_intertwine A B H Boundary.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example source_stable_path : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((H ∘Nv BoolPairStableProjectorN A) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example target_inverse_path : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((BoolPairStableInverseN B ∘Nv H) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example not_same_self_map : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((A ∘Nv H) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Fail Definition cannot_replace_target : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((A ∘Nv H) 2 Triangle) = (true,false) := eq_refl.
Example actual_rewrite : (H ∘Nv BoolPairStableInverseN A) ≈N (BoolPairStableInverseN B ∘Nv H).
Proof. setoid_rewrite (bool_pair_stable_inverse_intertwine A B H Boundary). reflexivity. Qed.
Section Unknown.
Context (a b h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (E : (h ∘Nv a) ≈N (b ∘Nv h)) (n : nat).
Example native_conversion : @EndIterate (FctCat (Δ^op) SetCat@{Set Set _ _}) _ a n = BoolPairIterateN a n.
Proof. reflexivity. Qed.
Example native_six : BoolPairStableProjectorN a = @EndIterate (FctCat (Δ^op) SetCat@{Set Set _ _}) _ a 6.
Proof. reflexivity. Qed.
Example native_five : BoolPairStableInverseN a = @EndIterate (FctCat (Δ^op) SetCat@{Set Set _ _}) _ a 5.
Proof. reflexivity. Qed.
Example unknown_intertwining := bool_pair_iterate_intertwine a b h E n.
End Unknown.
