From Cats Require Import Instance.Bool.CocyclePairRankOneConjugacy Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.
Definition A := BoolPairEndDecode ((true,true),(false,false)).
Definition N := BoolPairEndDecode ((false,true),(false,false)).
Definition Ha : BoolPairEndRank (BoolPairEndEncode A) = PairRankOne := eq_refl.
Definition Hn : BoolPairEndRank (BoolPairEndEncode N) = PairRankOne := eq_refl.
Definition I := BoolPairRankOneConjugatingIso A.
Example original_reverse : I.2.1 = BoolPairEndDecode
 (BoolPairEndAdj (BoolPairRankOneConjugator (BoolPairEndEncode A))).
Proof. reflexivity. Qed.
Example projection_normal : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N
 BoolPairEndDecode BoolPairEndProjection.
Proof. exact (bool_pair_rank_one_actual_conjugacy A Ha). Qed.
Example nilpotent_normal : @fmap _ _ (EndMonoidConjugationF (BoolPairRankOneConjugatingIso N)) tt tt N ≈N
 BoolPairEndDecode BoolPairNilpotentCode.
Proof. exact (bool_pair_rank_one_actual_conjugacy N Hn). Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example native_roundtrip : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((I.2.1 ∘Nv I.1) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example native_normal : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((@fmap _ _ (EndMonoidConjugationF I) tt tt A) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example actual_rewrite : (@fmap _ _ (EndMonoidConjugationF I) tt tt A) ≈N
 BoolPairEndDecode BoolPairEndProjection.
Proof. setoid_rewrite projection_normal. reflexivity. Qed.
Fail Definition not_identity_change : BoolPairRankOneConjugator (BoolPairEndEncode A) = BoolPairEndId := eq_refl.
Section Unknown.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Example unknown_inverse := bool_pair_rank_one_conjugating_inverse a.
End Unknown.
