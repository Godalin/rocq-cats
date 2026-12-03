From Cats Require Import Instance.Bool.CocyclePairRankOneImage Instance.Bool.CocycleModel
 Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.
Section Unknown.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (H : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne).
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Example source_view : (fst (bool_pair_rank_one_image a H)).1 =
 BoolPairRankOneProjectionN (BoolPairEndEncode a).
Proof. reflexivity. Qed.
Context (s : @Sub C BoolPairCocycleModel) (h : @Hom C BoolPairCocycleModel s)
 (K K' : @HomEq C _ _ a (@comp C _ _ _ (sub_mono _ s) h)).
Example original_mediator : BoolPairRankOneImageFactor a H s h K =
 @comp C _ _ _ h (BoolPairRankOneSectionN (BoolPairEndEncode a)).
Proof. reflexivity. Qed.
Example proof_independent_mediator : BoolPairRankOneImageFactor a H s h K =
 BoolPairRankOneImageFactor a H s h K'.
Proof. reflexivity. Qed.
Example unique_boundary (q : @Hom C BoolCocycleModel s)
 (Q : @HomEq C _ _ (@comp C _ _ _ (sub_mono _ s) q)
   (BoolPairRankOneInclusionN (BoolPairEndEncode a)))
 : @HomEq C _ _ q (BoolPairRankOneImageFactor a H s h K).
Proof. exact (bool_pair_rank_one_image_factor_unique a H s h K q Q). Qed.
End Unknown.
