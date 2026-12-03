From Cats Require Import Instance.Bool.CocyclePairEndomorphisms
  Cat.Core Cat.Functor.Core Cat.Natural.
Local Open Scope algebra_scope.
Definition Shear : BoolPairEndCode := ((true, false), (true, true)).
Definition Collapse : BoolPairEndCode := ((false, false), (false, true)).
Example all_sixteen_native (a b c d : bool)
  : BoolPairEndEncode (BoolPairEndDecode ((a,b),(c,d))) = ((a,b),(c,d)).
Proof. destruct a,b,c,d; reflexivity. Qed.
Example shear_after_collapse
  : BoolPairEndComp Shear Collapse = ((false,false),(true,true)).
Proof. reflexivity. Qed.
Example collapse_after_shear : BoolPairEndComp Collapse Shear = Collapse.
Proof. reflexivity. Qed.
Example old_shear_code : BoolPairEndEncode BoolPairShearN = Shear.
Proof. reflexivity. Qed.
Example zero_triangle_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolPairEndDecode BoolPairEndZero 2
        (two_cocycle_triangle_resp (M := BoolPairMonoid) (true,true))) = (false,false).
Proof. reflexivity. Qed.
Example mixed_triangle_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolPairEndDecode (BoolPairEndComp Shear Collapse) 2
        (two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true))) = (true,true).
Proof. reflexivity. Qed.
Example old_six_preserved (c : BoolPairAutCode)
  : BoolPairEndDecode (BoolPairEndEncode (BoolPairAutDecode c).1) ≈N (BoolPairAutDecode c).1.
Proof. apply bool_pair_end_decode_encode. Qed.
Example actual_composition_rewrite (c d : BoolPairEndCode)
  : (BoolPairEndDecode (BoolPairEndComp d c) ∘Nv IdN) ≈N
      ((BoolPairEndDecode d ∘Nv BoolPairEndDecode c) ∘Nv IdN).
Proof. setoid_rewrite bool_pair_end_decode_comp. reflexivity. Qed.
Example associativity_native (a b c : BoolPairEndCode)
  : BoolPairEndComp (BoolPairEndComp a b) c = BoolPairEndComp a (BoolPairEndComp b c).
Proof. apply bool_pair_end_comp_assoc. Qed.
Fail Definition composition_commutes
  : BoolPairEndComp Shear Collapse = BoolPairEndComp Collapse Shear := eq_refl.
