From Cats.Set.Simplicial Require Import Cocycle.ProductUniversal.
From Cats Require Import
  Data.Bool.CocycleProductMaps
  Data.Bool.CocycleEquivalences.

Definition Diagonal : BoolCocycleModel ⇒ BoolPairCocycleModel
  := CocycleModelPairN BoolS_Monoid BoolS_Monoid IdN IdN.
Definition PartialDiagonal : BoolCocycleModel ⇒ BoolPairCocycleModel
  := CocycleModelPairN BoolS_Monoid BoolS_Monoid BoolCocycleCollapseN IdN.

Example diagonal_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (Diagonal 2 bool_cocycle_triangle) = (true, true).
Proof. reflexivity. Qed.
Example independent_pair_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (PartialDiagonal 2 bool_cocycle_triangle) = (false, true).
Proof. reflexivity. Qed.
Example selected_mediator_is_native_pair (c : BoolCocycleModel 2)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid) (Diagonal 2 c)
      = (two_cocycle_triangle_value_resp (M := BoolS_Monoid) c,
         two_cocycle_triangle_value_resp (M := BoolS_Monoid) c).
Proof. reflexivity. Qed.
Example actual_section
  : (CocycleCoefficientN (CocycleProductFstF BoolS_Monoid BoolS_Monoid) ∘Nv Diagonal) ≈N IdN.
Proof. apply cocycle_model_pair_β1. Qed.
Example reconstruct_actual_swap
  : CocycleModelPairN BoolS_Monoid BoolS_Monoid
      (CocycleCoefficientN (CocycleProductFstF BoolS_Monoid BoolS_Monoid) ∘Nv BoolPairSwapN)
      (CocycleCoefficientN (CocycleProductSndF BoolS_Monoid BoolS_Monoid) ∘Nv BoolPairSwapN)
      ≈N BoolPairSwapN.
Proof. apply cocycle_model_pair_η. Qed.
