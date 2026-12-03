From Cats Require Import Instance.Bool.CocyclePairImageComparison Instance.Bool.CocycleModel
 Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode BoolPairNilpotentCode.
Definition B := BoolPairEndDecode ((true,false),(false,false)).
Example rank_a : BoolPairEndRank (BoolPairEndEncode A) = PairRankOne.
Proof. reflexivity. Qed.
Example rank_b : BoolPairEndRank (BoolPairEndEncode B) = PairRankOne.
Proof. reflexivity. Qed.
Definition IA := BoolPairRankOneInclusionN (BoolPairEndEncode A).
Definition IB := BoolPairRankOneInclusionN (BoolPairEndEncode B).
Definition H : (BoolPairImageProjector B ∘Nv IA) ≈N IA.
Proof. exact (bool_pair_image_projector_inclusion B). Qed.
Definition K : (BoolPairImageProjector A ∘Nv IB) ≈N IB.
Proof. exact (bool_pair_image_projector_inclusion A). Qed.
Definition Comparison := BoolPairImageCompare A B.
Definition Inverse := bool_pair_image_compare_iso A B H K.
Definition Triangle := two_cocycle_triangle_resp (M := BoolS_Monoid) true.
Example retained_reverse : Inverse.1 = BoolPairImageCompare B A.
Proof. reflexivity. Qed.
Example forward_computes : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
 (Comparison 2 Triangle) = true.
Proof. reflexivity. Qed.
Example reverse_computes : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
 (Inverse.1 2 Triangle) = true.
Proof. reflexivity. Qed.
Example inverse_rewrite : (Inverse.1 ∘Nv Comparison) ≈N (IdN : BoolCocycleModel ⇒ BoolCocycleModel).
Proof. setoid_rewrite (bool_pair_image_compare_inv_l A B H K). reflexivity. Qed.
Definition PairTriangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example original_a : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (A 2 PairTriangle) = (false,false).
Proof. reflexivity. Qed.
Example original_b : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (B 2 PairTriangle) = (true,false).
Proof. reflexivity. Qed.
Fail Definition same_original_map : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (A 2 PairTriangle) = two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (B 2 PairTriangle) := eq_refl.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (h : (BoolPairImageProjector b ∘Nv BoolPairRankOneInclusionN (BoolPairEndEncode a)) ≈N
  BoolPairRankOneInclusionN (BoolPairEndEncode a))
 (k : (BoolPairImageProjector a ∘Nv BoolPairRankOneInclusionN (BoolPairEndEncode b)) ≈N
  BoolPairRankOneInclusionN (BoolPairEndEncode b)).
Example stored_reverse : (bool_pair_image_compare_iso a b h k).1 = BoolPairImageCompare b a.
Proof. reflexivity. Qed.
End Unknown.
