From Cats Require Import
  Data.Bool.CocycleShear
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Simplicial Require Import Cocycle.AutomorphismAction.
Local Open Scope algebra_scope.
Definition Triangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true, true).
Example actual_shear_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolPairShearN 2 Triangle) = (false, true).
Proof. reflexivity. Qed.
Example stored_reverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (bool_pair_shear_equivalence.1 2 Triangle) = (false, true).
Proof. reflexivity. Qed.
Example stored_reverse_roundtrip
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (bool_pair_shear_equivalence.1 2 (BoolPairShearN 2 Triangle)) = (true, true).
Proof. reflexivity. Qed.
Example group_inverse_is_selected_map
  : (BoolPairShearAut⁻¹).1 = bool_pair_shear_equivalence.1.
Proof. reflexivity. Qed.
Example shear_then_swap
  : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt
      (BoolPairSwapAut ⋅ BoolPairShearAut) (true, false) = (false, true).
Proof. reflexivity. Qed.
Example swap_then_shear
  : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt
      (BoolPairShearAut ⋅ BoolPairSwapAut) (true, false) = (true, true).
Proof. reflexivity. Qed.
Example rewrite_inverse (x : BoolPairMonoid)
  : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt BoolPairShearAut⁻¹ x ≈S
      @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt BoolPairShearAut x.
Proof. setoid_rewrite bool_pair_shear_inverse. reflexivity. Qed.
Example cube_rewrites (x : BoolPairMonoid)
  : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt
      ((BoolPairShearAut ⋅ BoolPairSwapAut) ⋅
        ((BoolPairShearAut ⋅ BoolPairSwapAut) ⋅ (BoolPairShearAut ⋅ BoolPairSwapAut))) x ≈S x.
Proof. setoid_rewrite bool_pair_shear_swap_cube. apply two_cocycle_triangle_β. Qed.
Example distinct_from_identity := bool_pair_shear_not_identity.
Example distinct_from_swap := bool_pair_shear_not_swap.
Example noncommuting := bool_pair_shear_swap_not_commute.
Fail Definition shear_fixes_diagonal
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolPairShearN 2 Triangle) = (true, true) := eq_refl.

Example left_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (fst bool_pair_shear_equivalence.2) 2 (Triangle, t)) = (true, true).
Proof. reflexivity. Qed.
Example right_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (HomotopyToHom (snd bool_pair_shear_equivalence.2) 2 (Triangle, t)) = (true, true).
Proof. reflexivity. Qed.
