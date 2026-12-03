From Cats Require Import Instance.Bool.CocyclePairRankOneConjugacyCriterion Instance.Bool.CocycleModel
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.
Definition A := BoolPairEndDecode ((true,true),(false,false)).
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition Ha : BoolPairEndRank (BoolPairEndEncode A) = PairRankOne := eq_refl.
Definition Hp : BoolPairEndRank (BoolPairEndEncode P) = PairRankOne := eq_refl.
Definition Hn : BoolPairEndRank (BoolPairEndEncode N) = PairRankOne := eq_refl.
Definition I := BoolPairRankOneBetweenIso A P.
Example actual_conjugacy : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N P.
Proof. apply (bool_pair_rank_one_between_actual A P Ha Hp). reflexivity. Qed.
Example exact_criterion := bool_pair_rank_one_actual_conjugacy_iff A P Ha Hp.
Definition C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Example two_classes_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt N ≈N P).
Proof.
 intro E. pose proof (fst (bool_pair_rank_one_actual_conjugacy_iff N P Hn Hp) E) as Q.
 discriminate Q.
Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example native_conjugacy : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((@fmap _ _ (EndMonoidConjugationF I) tt tt A) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example native_roundtrip : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((I.2.1 ∘Nv I.1) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example actual_rewrite : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N P.
Proof. setoid_rewrite actual_conjugacy. reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Example original_inverse : (BoolPairRankOneBetweenIso a b).2.1 =
 BoolPairEndDecode (BoolPairEndAdj (BoolPairRankOneBetween (BoolPairEndEncode a) (BoolPairEndEncode b))).
Proof. reflexivity. Qed.
End Unknown.
