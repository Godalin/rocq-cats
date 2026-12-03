From Cats Require Import Instance.Bool.CocycleProduct Instance.Bool.CocycleEquivalences.

Definition PairTriangle : BoolPairCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolPairMonoid) (true, false).
Definition SplitTriangle := bool_cocycle_product_iso.1 2 PairTriangle.

Example first_coordinate_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid) (fst SplitTriangle) = true.
Proof. reflexivity. Qed.
Example second_coordinate_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid) (snd SplitTriangle) = false.
Proof. reflexivity. Qed.
Example inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((bool_cocycle_product_iso.2 2).1 SplitTriangle) = (true, false).
Proof. reflexivity. Qed.
Example exchange_computes
  : (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (fst (BoolCocycleExchangeN 2 SplitTriangle)),
      two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (snd (BoolCocycleExchangeN 2 SplitTriangle))) = (false, true).
Proof. reflexivity. Qed.
Example actual_swap_square
  : bool_cocycle_product_iso.1 2 (BoolPairSwapN 2 PairTriangle) ≈S
      BoolCocycleExchangeN 2 SplitTriangle.
Proof. exact (bool_cocycle_product_swap 2 PairTriangle). Qed.
