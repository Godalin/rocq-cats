From Cats Require Import Instance.Bool.CocyclePairRankOneImage Instance.Bool.CocycleModel
 Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode BoolPairNilpotentCode.
Definition Rank : BoolPairEndRank (BoolPairEndEncode A) = PairRankOne := eq_refl.
Definition Candidate := bool_pair_rank_one_image A Rank.
Definition Triangle : BoolPairCocycleModel 2
 := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example original_factor_computes
 : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
   ((fst Candidate).1 2 Triangle) = true.
Proof. reflexivity. Qed.
Definition C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Definition S : @Sub C BoolPairCocycleModel.
Proof.
 unshelve refine ({|sub := _; sub_mono := _|} : @Sub C BoolPairCocycleModel).
 - exact BoolCocycleModel.
 - exact (BoolPairRankOneImageMono A).
Defined.
Definition Factor := BoolPairRankOneProjectionN (BoolPairEndEncode A).
Definition Equation : @HomEq C _ _ A (@comp C _ _ _ (sub_mono _ S) Factor).
Proof. symmetry. exact (bool_pair_rank_one_actual_factor A Rank). Qed.
Definition Mediator := BoolPairRankOneImageFactor A Rank S Factor Equation.
Definition SingleTriangle : BoolCocycleModel 2
 := two_cocycle_triangle_resp (M := BoolS_Monoid) true.
Example retained_section_computes
 : two_cocycle_triangle_value_resp (M := BoolS_Monoid) (Mediator 2 SingleTriangle) = true.
Proof. reflexivity. Qed.
Example original_not_mutual :
 two_cocycle_triangle_value_resp (M := BoolS_Monoid)
 ((BoolPairRankOneProjectionN (BoolPairEndEncode A) ∘Nv
   BoolPairRankOneInclusionN (BoolPairEndEncode A)) 2 SingleTriangle) = false.
Proof. reflexivity. Qed.
Example source_boundary := bool_pair_rank_one_image_factor_source A Rank S Factor Equation.
Example target_boundary := bool_pair_rank_one_image_factor_target A Rank S Factor Equation.
Example actual_rewrite
 : (Mediator ∘Nv Factor) ≈N Factor.
Proof. setoid_rewrite (bool_pair_rank_one_image_factor_source A Rank S Factor Equation). reflexivity. Qed.
Fail Definition wrong_retraction_mediator
 : two_cocycle_triangle_value_resp (M := BoolS_Monoid) (Mediator 2 SingleTriangle) = false := eq_refl.
