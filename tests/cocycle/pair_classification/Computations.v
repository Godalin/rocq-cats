From Cats Require Import
  Data.Bool.CocyclePairClassification
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Simplicial Require Import Cocycle.AutomorphismAction.
Local Open Scope algebra_scope.
Example all_six_compute (c : BoolPairAutCode)
  : BoolPairAutEncode (BoolPairAutDecode c) = c.
Proof. destruct c; reflexivity. Qed.
Example cycle_code : BoolPairAutEncode (BoolPairShearAut ⋅ BoolPairSwapAut) = PairShearSwap.
Proof. reflexivity. Qed.
Example reverse_cycle_code
  : BoolPairAutEncode ((BoolPairShearAut ⋅ BoolPairSwapAut)⁻¹) = PairSwapShear.
Proof. reflexivity. Qed.
Example inverse_code_rewrites : BoolPairAutEncode BoolPairShearAut⁻¹ = PairShear.
Proof.
  transitivity (BoolPairAutEncode BoolPairShearAut).
  - apply bool_pair_aut_encode_proper. exact bool_pair_shear_inverse.
  - reflexivity.
Qed.
Example complete_native_action (f : BoolPairAutGroup) (x : BoolPairMonoid)
  : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt
      (BoolPairAutDecode (BoolPairAutEncode f)) x ≈S
      @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f x.
Proof. setoid_rewrite bool_pair_aut_decode_encode. reflexivity. Qed.
Example all_inverse_codes (c : BoolPairAutCode)
  : BoolPairAutEncode ((BoolPairAutDecode c)⁻¹) = BoolPairAutCodeInv c.
Proof. destruct c; reflexivity. Qed.
Example representative_triangle
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((BoolPairAutDecode PairShearSwap).1 2
        (two_cocycle_triangle_resp (M := BoolPairMonoid) (true, false))) = (true, true).
Proof. reflexivity. Qed.
Example representative_inverse_triangle
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      ((BoolPairAutDecode PairShearSwap).2.1 2
        (two_cocycle_triangle_resp (M := BoolPairMonoid) (true, false))) = (false, true).
Proof. reflexivity. Qed.
Fail Definition wrong_cycle_code
  : BoolPairAutEncode (BoolPairShearAut ⋅ BoolPairSwapAut) = PairSwapShear := eq_refl.
