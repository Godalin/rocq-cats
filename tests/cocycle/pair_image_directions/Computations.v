From Cats Require Import Instance.Bool.CocyclePairImageDirections Instance.Bool.CocycleModel
 Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode BoolPairNilpotentCode.
Definition B := BoolPairEndDecode BoolPairEndProjection.
Definition D := BoolPairEndDecode ((false,false),(false,true)).
Definition E := BoolPairEndDecode ((true,true),(false,false)).
Definition Ha : BoolPairEndRank (BoolPairEndEncode A) = PairRankOne := eq_refl.
Definition Hb : BoolPairEndRank (BoolPairEndEncode B) = PairRankOne := eq_refl.
Definition Hd : BoolPairEndRank (BoolPairEndEncode D) = PairRankOne := eq_refl.
Definition He : BoolPairEndRank (BoolPairEndEncode E) = PairRankOne := eq_refl.
Example first_line : BoolPairImageDirection (BoolPairEndEncode A) = (true,false).
Proof. reflexivity. Qed.
Example second_line : BoolPairImageDirection (BoolPairEndEncode D) = (false,true).
Proof. reflexivity. Qed.
Example diagonal_line : BoolPairImageDirection (BoolPairEndEncode E) = (true,true).
Proof. reflexivity. Qed.
Definition SameImage : (BoolPairImageProjector B ∘Nv A) ≈N A.
Proof. apply (snd (bool_pair_image_direction_containment_iff A B Ha Hb)). reflexivity. Qed.
Definition SameImageBack : (BoolPairImageProjector A ∘Nv B) ≈N B.
Proof. apply (snd (bool_pair_image_direction_containment_iff B A Hb Ha)). reflexivity. Qed.
Definition Inverse := bool_pair_rank_one_image_compare_iso A B Ha Hb SameImage SameImageBack.
Example retained_reverse : Inverse.1 = BoolPairImageCompare B A.
Proof. reflexivity. Qed.
Example coordinate_images_distinct : ¬ ((BoolPairImageProjector D ∘Nv A) ≈N A).
Proof. intro H. pose proof (fst (bool_pair_image_direction_containment_iff A D Ha Hd) H) as Q. discriminate Q. Qed.
Example diagonal_image_distinct : ¬ ((BoolPairImageProjector E ∘Nv A) ≈N A).
Proof. intro H. pose proof (fst (bool_pair_image_direction_containment_iff A E Ha He) H) as Q. discriminate Q. Qed.
Example second_diagonal_distinct : ¬ ((BoolPairImageProjector E ∘Nv D) ≈N D).
Proof. intro H. pose proof (fst (bool_pair_image_direction_containment_iff D E Hd He) H) as Q. discriminate Q. Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example diagonal_computes : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (E 2 Triangle) = (true,true).
Proof. reflexivity. Qed.
Example actual_rewrite : (BoolPairImageProjector B ∘Nv A) ≈N A.
Proof. setoid_rewrite SameImage. reflexivity. Qed.
Fail Definition no_zero_direction : BoolPairImageDirection (BoolPairEndEncode E) = (false,false) := eq_refl.
Fail Definition rank_zero_not_one : BoolPairEndRank BoolPairEndZero = PairRankOne := eq_refl.
Fail Definition rank_two_not_one : BoolPairEndRank BoolPairEndId = PairRankOne := eq_refl.
Section SpecifiedEquality.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (Q : a ≈N b).
Example direction_rewrite : BoolPairImageDirection (BoolPairEndEncode a) =
 BoolPairImageDirection (BoolPairEndEncode b).
Proof. rewrite (bool_pair_end_encode_proper a b Q). reflexivity. Qed.
End SpecifiedEquality.
