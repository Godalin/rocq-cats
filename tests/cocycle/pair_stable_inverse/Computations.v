From Cats Require Import Instance.Bool.CocyclePairStableInverse Instance.Bool.CocycleModel
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition R := BoolPairEndDecode ((false,true),(true,true)).
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Definition Generator := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example native_nilpotent_inverse : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableInverseN N 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example native_cycle_inverse : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableInverseN R 2 Generator) = (true,true).
Proof. reflexivity. Qed.
Example native_projection_inverse : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (BoolPairStableInverseN P 2 Generator) = (true,false).
Proof. reflexivity. Qed.
Example not_full_inverse : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((BoolPairStableInverseN N ∘Nv N) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example nilpotent_still_nonzero : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (N 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Fail Definition no_full_inverse_law : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (((N ∘Nv BoolPairStableInverseN N) ∘Nv N) 2 Triangle) = (true,false) := eq_refl.
Example sandwich_rewrite : ((BoolPairStableInverseN R ∘Nv R) ∘Nv BoolPairStableInverseN R) ≈N
 BoolPairStableInverseN R.
Proof. setoid_rewrite (bool_pair_stable_inverse_sandwich R). reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (E : a ≈N b).
Example actual_rewrite : BoolPairStableInverseN a ≈N BoolPairStableInverseN b.
Proof. setoid_rewrite E. reflexivity. Qed.
Context (H : BoolPairEndDet (BoolPairEndEncode a) = true).
Example original_witness : (bool_pair_stable_inverse_is_iso a H).1 = BoolPairIterateN a 5.
Proof. reflexivity. Qed.
Example selected_inverse (K : @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ a)
 : BoolPairStableInverseN a ≈N K.1.
Proof. exact (bool_pair_stable_inverse_selected a H K). Qed.
End Unknown.
