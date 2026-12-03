From Cats Require Import Instance.Bool.CocyclePairRankOne Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.
Definition C := BoolPairNilpotentCode.
Definition PairTriangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Definition SingleTriangle : BoolCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolS_Monoid) true.
Example rank_one : BoolPairEndRank C = PairRankOne.
Proof. reflexivity. Qed.
Example projection_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (BoolPairRankOneProjectionN C 2 PairTriangle) = true.
Proof. reflexivity. Qed.
Example factor_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((BoolPairRankOneInclusionN C ∘Nv BoolPairRankOneProjectionN C) 2 PairTriangle) = (true,false).
Proof. reflexivity. Qed.
Example separate_retraction_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((BoolPairRankOneRetractionN C ∘Nv BoolPairRankOneInclusionN C) 2 SingleTriangle) = true.
Proof. reflexivity. Qed.
Example separate_section_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((BoolPairRankOneProjectionN C ∘Nv BoolPairRankOneSectionN C) 2 SingleTriangle) = true.
Proof. reflexivity. Qed.
Example factors_do_not_cancel
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((BoolPairRankOneProjectionN C ∘Nv BoolPairRankOneInclusionN C) 2 SingleTriangle) = false.
Proof. reflexivity. Qed.
Example nilpotent_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((BoolPairEndDecode C ∘Nv BoolPairEndDecode C) 2 PairTriangle) = (false,false).
Proof. reflexivity. Qed.
Example factor_rewrites
  : ((BoolPairRankOneInclusionN C ∘Nv BoolPairRankOneProjectionN C) ∘Nv IdN) ≈N
      (BoolPairEndDecode C ∘Nv IdN).
Proof. setoid_rewrite (bool_pair_rank_one_factor C eq_refl). reflexivity. Qed.
Fail Definition incorrect_mutual_inverse
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((BoolPairRankOneProjectionN C ∘Nv BoolPairRankOneInclusionN C) 2 SingleTriangle) = true := eq_refl.
