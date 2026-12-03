From Cats Require Import Instance.Bool.CocyclePairPolynomialInverse
 Instance.Bool.CocyclePairPolynomialCoordinates Instance.Bool.CocyclePairPolynomialArithmetic
 Instance.Bool.CocyclePairDecomposition Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocyclePairInvertibility Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition C := BoolPairEndDecode ((false,true),(true,true)).

Example nilpotent_norm (u v : bool)
  : BoolPairPolynomialNorm BoolPairNilpotentCode (u,v) =
    xorb (xorb u (andb (andb u v) false)) (andb v false).
Proof. reflexivity. Qed.

Example projection_singular : BoolPairPolynomialNorm (BoolPairEndEncode P) (false,true) = false.
Proof. reflexivity. Qed.

Example cycle_nonzero_norm (u v : bool) (H : orb u v = true)
  : BoolPairPolynomialNorm (BoolPairEndEncode C) (u,v) = true.
Proof. destruct u,v; reflexivity || discriminate H. Qed.

Definition ShearInverse := bool_pair_polynomial_inverse N (true,true) eq_refl.
Definition CycleInverse := bool_pair_polynomial_inverse C (false,true) eq_refl.

Example native_shear_reverse
  : ShearInverse.1 = BoolPairEndDecode ((true,false),(true,true)).
Proof. reflexivity. Qed.

Example native_cycle_reverse
  : CycleInverse.1 = BoolPairEndDecode ((true,true),(true,false)).
Proof. reflexivity. Qed.

Example actual_cycle_reverse : CycleInverse.1 ≈N BoolPairSumN C IdN.
Proof. exact (bool_pair_polynomial_inverse_eval C (false,true) eq_refl). Qed.

Example actual_shear_reverse : ShearInverse.1 ≈N BoolPairSumN N IdN.
Proof. exact (bool_pair_polynomial_inverse_eval N (true,true) eq_refl). Qed.

Example given_reverse (K : is_cocycle_homotopy_equiv (BoolPairPolynomialN C (false,true)))
  : CycleInverse.1 ≈N K.1.
Proof. exact (bool_pair_polynomial_inverse_selected C (false,true) eq_refl K). Qed.

Example nilpotent_no_inverse : ¬ is_cocycle_homotopy_equiv (BoolPairPolynomialN N (false,true)).
Proof.
  intro H. pose proof (fst (bool_pair_polynomial_invertible_iff N (false,true)) H) as K.
  discriminate K.
Qed.

Example projection_no_inverse : ¬ is_cocycle_homotopy_equiv (BoolPairPolynomialN P (false,true)).
Proof.
  intro H. pose proof (fst (bool_pair_polynomial_invertible_iff P (false,true)) H) as K.
  discriminate K.
Qed.

Example actual_reverse_rewrite : (CycleInverse.1 ∘Nv C) ≈N IdN.
Proof.
  rewrite actual_cycle_reverse.
  exact (bool_pair_polynomial_comp C (true,true) (false,true)).
Qed.

Example scalar_identity_inverse
  : BoolPairPolynomialNorm BoolPairEndId (false,true) = true.
Proof. reflexivity. Qed.

Example actual_forward_reverse : (C ∘Nv CycleInverse.1) ≈N IdN.
Proof.
  rewrite actual_cycle_reverse.
  exact (bool_pair_polynomial_comp C (false,true) (true,true)).
Qed.

Example unknown_witness_native (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) p
  (D : BoolPairPolynomialNorm (BoolPairEndEncode a) p = true)
  : (bool_pair_polynomial_inverse a p D).1 =
    BoolPairEndDecode (BoolPairEndAdj (BoolPairEndEncode (BoolPairPolynomialN a p))).
Proof. reflexivity. Qed.
