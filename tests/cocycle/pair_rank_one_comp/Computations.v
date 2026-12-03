From Cats Require Import Instance.Bool.CocyclePairRankOneComposition Instance.Bool.CocycleModel
 Instance.Bool.CocyclePairOrbits Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition Hn : BoolPairEndRank (BoolPairEndEncode N) = PairRankOne := eq_refl.
Definition Hp : BoolPairEndRank (BoolPairEndEncode P) = PairRankOne := eq_refl.
Example left_zero_scalar : BoolPairRankOneInteraction (BoolPairEndEncode N) (BoolPairEndEncode P) = false.
Proof. reflexivity. Qed.
Example right_survives_scalar : BoolPairRankOneInteraction (BoolPairEndEncode P) (BoolPairEndEncode N) = true.
Proof. reflexivity. Qed.
Example zero_order : (N ∘Nv P) ≈N BoolPairEndDecode BoolPairEndZero.
Proof. apply (snd (bool_pair_rank_one_actual_comp_zero_iff N P Hn Hp)). reflexivity. Qed.
Example surviving_order : (P ∘Nv N) ≈N N.
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example nilpotent_square : (N ∘Nv N) ≈N BoolPairEndDecode BoolPairEndZero.
Proof. exact (bool_pair_rank_one_actual_square N Hn). Qed.
Example idempotent_square : (P ∘Nv P) ≈N P.
Proof. exact (bool_pair_rank_one_actual_square P Hp). Qed.
Example surviving_direction : BoolPairImageDirection (BoolPairEndEncode (P ∘Nv N)) =
 BoolPairImageDirection (BoolPairEndEncode P).
Proof. apply (bool_pair_rank_one_actual_comp_direction P N Hp Hn). reflexivity. Qed.
Example rank_survives : BoolPairEndRank (BoolPairEndEncode (P ∘Nv N)) = PairRankOne.
Proof. rewrite bool_pair_end_encode_comp, (bool_pair_rank_one_comp_rank _ _ Hp Hn). reflexivity. Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example first_composite_computes : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((N ∘Nv P) 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example reverse_composite_computes : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((P ∘Nv N) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example actual_rewrite : ((P ∘Nv P) ∘Nv N) ≈N (P ∘Nv N).
Proof. setoid_rewrite idempotent_square. reflexivity. Qed.
Fail Definition wrong_order_scalar : BoolPairRankOneInteraction (BoolPairEndEncode N)
 (BoolPairEndEncode P) = true := eq_refl.
Fail Definition not_all_idempotent : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((N ∘Nv N) 2 Triangle) = (true,false) := eq_refl.
Example original_middle_scalar : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
 ((BoolPairRankOneProjectionN (BoolPairEndEncode N) ∘Nv
   BoolPairRankOneInclusionN (BoolPairEndEncode P)) 2
   (two_cocycle_triangle_resp (M := BoolS_Monoid) true)) = false.
Proof. reflexivity. Qed.
