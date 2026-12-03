From Cats Require Import Instance.Bool.CocyclePairCompleteConjugacy Instance.Bool.CocycleModel
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.
Definition Z := BoolPairEndDecode BoolPairEndZero.
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition D := BoolPairEndDecode BoolPairEndId.
Definition A := BoolPairEndDecode ((true,true),(false,false)).
Definition C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Definition I := BoolPairConjugacyBetweenIso A P.
Example same_class : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N P.
Proof. apply bool_pair_conjugacy_between_actual. reflexivity. Qed.
Example zero_rank_one_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt Z ≈N P).
Proof. intro E. pose proof (fst (bool_pair_actual_conjugacy_iff Z P) E) as Q. discriminate Q. Qed.
Example rank_one_invertible_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt N ≈N D).
Proof. intro E. pose proof (fst (bool_pair_actual_conjugacy_iff N D) E) as Q. discriminate Q. Qed.
Example zero_invertible_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt Z ≈N D).
Proof. intro E. pose proof (fst (bool_pair_actual_conjugacy_iff Z D) E) as Q. discriminate Q. Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example native_conjugacy : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((@fmap _ _ (EndMonoidConjugationF I) tt tt A) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example native_roundtrip : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((I.2.1 ∘Nv I.1) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example actual_rewrite : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N P.
Proof. setoid_rewrite same_class. reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Example retained_inverse : (BoolPairConjugacyBetweenIso a b).2.1 = BoolPairEndDecode
 (BoolPairEndAdj (BoolPairConjugacyBetween (BoolPairEndEncode a) (BoolPairEndEncode b))).
Proof. reflexivity. Qed.
Example all_cases := bool_pair_conjugacy_normal_cases (BoolPairEndEncode a).
Example exact_criterion := bool_pair_actual_conjugacy_iff a b.
End Unknown.
