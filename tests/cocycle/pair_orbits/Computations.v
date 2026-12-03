From Cats Require Import Instance.Bool.CocyclePairOrbits Cat.Core Cat.Functor.Core Cat.Natural.
Definition Original := BoolPairShearN ∘Nv BoolPairEndDecode ((false,false),(false,true)).
Definition Target := BoolPairEndDecode BoolPairEndProjection.
Definition SameRank : BoolPairEndRank (BoolPairEndEncode Original) =
  BoolPairEndRank (BoolPairEndEncode Target) := eq_refl.
Definition Witness := bool_pair_orbit_of_rank Original Target SameRank.
Definition Triangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example actual_left_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid) (Witness.1 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Example actual_left_reverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((fst Witness.2.2).1 2 Triangle) = (true,true).
Proof. reflexivity. Qed.
Example actual_right_reverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((fst (snd Witness.2.2)).1 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Example selected_left_cylinder (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (fst (fst Witness.2.2).2) 2 (Triangle,t)) = (true,false).
Proof. reflexivity. Qed.
Example supplied_original_compares
  : (Witness.1 ∘Nv (Original ∘Nv Witness.2.1)) ≈N Target.
Proof. exact (snd (snd Witness.2.2)). Qed.
Example actual_comparison_rewrites
  : ((Witness.1 ∘Nv (Original ∘Nv Witness.2.1)) ∘Nv IdN) ≈N (Target ∘Nv IdN).
Proof. setoid_rewrite supplied_original_compares. reflexivity. Qed.
Example selected_forward_triangle
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((Witness.1 ∘Nv (Original ∘Nv Witness.2.1)) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example different_ranks_excluded
  : ¬ is_bool_pair_two_sided (BoolPairEndDecode BoolPairEndZero) Target.
Proof. intro H. pose proof (bool_pair_rank_of_orbit _ _ H) as E. discriminate E. Qed.
Example rank_one_not_rank_two
  : ¬ is_bool_pair_two_sided Target (BoolPairEndDecode BoolPairEndId).
Proof. intro H. pose proof (bool_pair_rank_of_orbit _ _ H) as E. discriminate E. Qed.
Fail Definition wrong_selected_reverse
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((fst Witness.2.2).1 2 Triangle) = (false,true) := eq_refl.

Definition Representative := BoolPairEndDecode (BoolPairEndEncode Original).
Definition RepresentativeEq : Original ≈N Representative.
Proof. symmetry. apply bool_pair_end_decode_encode. Qed.
Definition Transported := bool_pair_two_sided_equiv
  RepresentativeEq (reflexivity Target) Witness.
Example transported_change_is_same : Transported.1 = Witness.1.
Proof. reflexivity. Qed.
Example transported_inverse_is_same : (fst Transported.2.2).1 = (fst Witness.2.2).1.
Proof. reflexivity. Qed.
