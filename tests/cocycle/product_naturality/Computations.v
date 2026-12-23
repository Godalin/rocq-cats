From Cats Require Import
  Data.Bool.CocycleProductMaps
  Data.Bool.CocycleEquivalences
  Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import Product.

Definition PairTriangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true, true).
Definition Coordinates := bool_cocycle_product_iso.1 2 PairTriangle.
Definition ChangeFactors := @PointwiseProductN _ _ SetCat_HasProduct _ _ _ _
  BoolCocycleCollapseN (IdN : BoolCocycleModel ⇒ BoolCocycleModel).

Example changed_pair_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolCocycleCollapseFirstN 2 PairTriangle) = (false, true).
Proof. reflexivity. Qed.
Example independent_factors_compute
  : (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (fst (ChangeFactors 2 Coordinates)),
      two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (snd (ChangeFactors 2 Coordinates))) = (false, true).
Proof. reflexivity. Qed.
Example split_square
  : bool_cocycle_product_iso.1 2 (BoolCocycleCollapseFirstN 2 PairTriangle) ≈S
      ChangeFactors 2 Coordinates.
Proof. exact (cocycle_product_split_naturality BoolCollapseF (IdF : Fct B(BoolS_Monoid) _) 2 PairTriangle). Qed.
Example inverse_comparison_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((bool_cocycle_product_iso.2 2).1 (ChangeFactors 2 Coordinates)) = (false, true).
Proof. reflexivity. Qed.
Example both_collapses_compute
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((BoolCocycleCollapseSecondN ∘Nv BoolCocycleCollapseFirstN) 2 PairTriangle) = (false, false).
Proof. reflexivity. Qed.
Definition distinct_generated_operations := bool_cocycle_coordinate_collapses_not_homotopic.
