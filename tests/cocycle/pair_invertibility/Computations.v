From Cats Require Import Instance.Bool.CocyclePairInvertibility
  Cat.Core Cat.Functor.Core Cat.Natural.
Local Open Scope algebra_scope.
Definition Cycle := (BoolPairShearAut ⋅ BoolPairSwapAut).1.
Definition CyclePositive : BoolPairEndDet (BoolPairEndEncode Cycle) = true := eq_refl.
Definition CycleInverse := bool_pair_end_inverse Cycle CyclePositive.
Definition Triangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example reverse_map_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (CycleInverse.1 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Example roundtrip_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (CycleInverse.1 2 (Cycle 2 Triangle)) = (true,false).
Proof. reflexivity. Qed.
Example left_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (fst CycleInverse.2) 2 (Triangle,t)) = (true,false).
Proof. reflexivity. Qed.
Example right_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (snd CycleInverse.2) 2 (Triangle,t)) = (true,false).
Proof. reflexivity. Qed.
Definition OldCycleInverse := cocycle_is_iso_homotopy_equiv Cycle
  (BoolPairShearAut ⋅ BoolPairSwapAut).2.
Example independent_selected_inverse
  : CycleInverse.1 ≈N OldCycleInverse.1.
Proof. apply bool_pair_end_inverse_unique. Qed.
Example singular_zero : BoolPairEndDet BoolPairEndZero = false.
Proof. reflexivity. Qed.
Example singular_rank_one : BoolPairEndDet ((true,true),(true,true)) = false.
Proof. reflexivity. Qed.
Example all_six_positive (c : BoolPairAutCode)
  : BoolPairEndDet (BoolPairEndEncode (BoolPairAutDecode c).1) = true.
Proof. destruct c; reflexivity. Qed.
Example actual_singular_obstruction
  : ¬ is_cocycle_homotopy_equiv (BoolPairEndDecode ((true,true),(true,true))).
Proof. intro H. pose proof (bool_pair_end_inverse_det _ H) as E. discriminate E. Qed.
Fail Definition wrong_reverse_direction
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (CycleInverse.1 2 Triangle) = (true,true) := eq_refl.
