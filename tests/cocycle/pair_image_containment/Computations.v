From Cats Require Import Instance.Bool.CocyclePairImageContainment Instance.Bool.CocycleModel
 Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode BoolPairNilpotentCode.
Definition B := BoolPairEndDecode ((true,false),(false,false)).
Definition D := BoolPairEndDecode ((false,false),(false,true)).
Definition Ha : BoolPairEndRank (BoolPairEndEncode A) = PairRankOne := eq_refl.
Definition Hb : BoolPairEndRank (BoolPairEndEncode B) = PairRankOne := eq_refl.
Definition Hd : BoolPairEndRank (BoolPairEndEncode D) = PairRankOne := eq_refl.
Definition H : (BoolPairImageProjector B ∘Nv A) ≈N A.
Proof.
 apply (snd (bool_pair_rank_one_image_containment A Ha B)).
 exact (bool_pair_image_projector_inclusion B).
Qed.
Definition K : (BoolPairImageProjector A ∘Nv B) ≈N B.
Proof.
 apply (snd (bool_pair_rank_one_image_containment B Hb A)).
 exact (bool_pair_image_projector_inclusion A).
Qed.
Definition Inverse := bool_pair_rank_one_image_compare_iso A B Ha Hb H K.
Example original_reverse : Inverse.1 = BoolPairImageCompare B A.
Proof. reflexivity. Qed.
Example actual_inverse : (Inverse.1 ∘Nv BoolPairImageCompare A B) ≈N
 (IdN : BoolCocycleModel ⇒ BoolCocycleModel).
Proof. exact (fst Inverse.2). Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example image_misses : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((BoolPairImageProjector D ∘Nv A) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example original_hits : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (A 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example equal_rank_different_images : ¬ ((BoolPairImageProjector D ∘Nv A) ≈N A).
Proof.
 intro E. pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
 _ _ (E 2 Triangle)) as Q. destruct Q as [Q _]. discriminate Q.
Qed.
Example section_rewrite : (A ∘Nv BoolPairRankOneSectionN (BoolPairEndEncode A)) ≈N
 BoolPairRankOneInclusionN (BoolPairEndEncode A).
Proof. setoid_rewrite (bool_pair_rank_one_image_section A Ha). reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
 (hb : BoolPairEndRank (BoolPairEndEncode b) = PairRankOne)
 (h : (BoolPairImageProjector b ∘Nv a) ≈N a)
 (k : (BoolPairImageProjector a ∘Nv b) ≈N b).
Example unknown_stored_inverse : (bool_pair_rank_one_image_compare_iso a b ha hb h k).1 =
 BoolPairImageCompare b a.
Proof. reflexivity. Qed.
End Unknown.
