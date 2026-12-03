From Cats Require Import Instance.Bool.CocyclePairInvertibleConjugacyCriterion Instance.Bool.CocycleModel
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.
Definition A := BoolPairEndDecode ((true,false),(true,true)).
Definition S := BoolPairEndDecode ((false,true),(true,false)).
Definition R := BoolPairEndDecode ((false,true),(true,true)).
Definition D := BoolPairEndDecode BoolPairEndId.
Definition Ha : BoolPairEndDet (BoolPairEndEncode A) = true := eq_refl.
Definition Hs : BoolPairEndDet (BoolPairEndEncode S) = true := eq_refl.
Definition Hr : BoolPairEndDet (BoolPairEndEncode R) = true := eq_refl.
Definition Hd : BoolPairEndDet (BoolPairEndEncode D) = true := eq_refl.
Definition C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Definition I := BoolPairInvertibleBetweenIso A S.
Example same_class : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N S.
Proof. apply (bool_pair_invertible_between_actual A S Ha Hs). reflexivity. Qed.
Example id_swap_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt D ≈N S).
Proof. intro E. pose proof (fst (bool_pair_invertible_actual_conjugacy_iff D S Hd Hs) E) as Q. discriminate Q. Qed.
Example swap_cycle_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt S ≈N R).
Proof. intro E. pose proof (fst (bool_pair_invertible_actual_conjugacy_iff S R Hs Hr) E) as Q. discriminate Q. Qed.
Example id_cycle_distinct : ¬ (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
 @fmap _ _ (EndMonoidConjugationF i) tt tt D ≈N R).
Proof. intro E. pose proof (fst (bool_pair_invertible_actual_conjugacy_iff D R Hd Hr) E) as Q. discriminate Q. Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example native_conjugacy : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((@fmap _ _ (EndMonoidConjugationF I) tt tt A) 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Example actual_rewrite : @fmap _ _ (EndMonoidConjugationF I) tt tt A ≈N S.
Proof. setoid_rewrite same_class. reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Example original_reverse : (BoolPairInvertibleBetweenIso a b).2.1 = BoolPairEndDecode
 (BoolPairEndAdj (BoolPairInvertibleBetween (BoolPairEndEncode a) (BoolPairEndEncode b))).
Proof. reflexivity. Qed.
End Unknown.
