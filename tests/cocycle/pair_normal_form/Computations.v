From Cats Require Import Instance.Bool.CocyclePairNormalForm
  Cat.Core Cat.Functor.Core Cat.Natural.
Definition Singular : BoolPairEndCode := ((true,true),(true,true)).
Definition LeftInverse := bool_pair_end_left_equivalence Singular.
Definition Triangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example zero_rank : BoolPairEndRank BoolPairEndZero = PairRankZero.
Proof. reflexivity. Qed.
Example singular_rank : BoolPairEndRank Singular = PairRankOne.
Proof. reflexivity. Qed.
Example all_six_rank_two (c : BoolPairAutCode)
  : BoolPairEndRank (BoolPairEndEncode (BoolPairAutDecode c).1) = PairRankTwo.
Proof. destruct c; reflexivity. Qed.
Example left_change_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolPairEndDecode (BoolPairEndLeft Singular) 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Example chosen_left_reverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (LeftInverse.1 2 Triangle) = (true,true).
Proof. reflexivity. Qed.
Example chosen_left_roundtrip
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (LeftInverse.1 2 (BoolPairEndDecode (BoolPairEndLeft Singular) 2 Triangle)) = (true,false).
Proof. reflexivity. Qed.
Example cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (fst LeftInverse.2) 2 (Triangle,t)) = (true,false).
Proof. reflexivity. Qed.
Example all_sixteen_normalize (a b c d : bool)
  : BoolPairEndComp (BoolPairEndLeft ((a,b),(c,d)))
      (BoolPairEndComp ((a,b),(c,d)) (BoolPairEndRight ((a,b),(c,d)))) =
      BoolPairEndNormal ((a,b),(c,d)).
Proof. destruct a,b,c,d; reflexivity. Qed.
Definition Original := BoolPairShearN ∘Nv BoolPairEndDecode ((false,false),(false,true)).
Definition OriginalCode := BoolPairEndEncode Original.
Example original_nonrepresentative_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((BoolPairEndDecode (BoolPairEndLeft OriginalCode) ∘Nv
        (Original ∘Nv BoolPairEndDecode (BoolPairEndRight OriginalCode))) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example actual_normalization_rewrites
  : ((BoolPairEndDecode (BoolPairEndLeft OriginalCode) ∘Nv
      (Original ∘Nv BoolPairEndDecode (BoolPairEndRight OriginalCode))) ∘Nv IdN) ≈N
    (BoolPairEndDecode (BoolPairEndNormal OriginalCode) ∘Nv IdN).
Proof. setoid_rewrite (bool_pair_end_actual_normalize Original). reflexivity. Qed.
Fail Definition singular_is_identity_normal_form
  : BoolPairEndNormal Singular = BoolPairEndId := eq_refl.
