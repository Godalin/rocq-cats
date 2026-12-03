From Cats Require Import Instance.Bool.CocyclePairPolynomialArithmetic
 Instance.Bool.CocyclePairPolynomialCoordinates Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition C := BoolPairEndDecode ((false,true),(true,true)).

(* The same parameter has three genuinely different square laws. *)
Example native_nilpotent_square
  : BoolPairPolynomialComp (BoolPairEndEncode N) (false,true) (false,true) = (false,false).
Proof. reflexivity. Qed.

Example native_projection_square
  : BoolPairPolynomialComp (BoolPairEndEncode P) (false,true) (false,true) = (false,true).
Proof. reflexivity. Qed.

Example native_cycle_square
  : BoolPairPolynomialComp (BoolPairEndEncode C) (false,true) (false,true) = (true,true).
Proof. reflexivity. Qed.

Example actual_cycle_square : (C ∘Nv C) ≈N BoolPairSumN C IdN.
Proof. exact (bool_pair_polynomial_comp C (false,true) (false,true)). Qed.

Example actual_nilpotent_shear_square
  : (BoolPairSumN N IdN ∘Nv BoolPairSumN N IdN) ≈N IdN.
Proof. exact (bool_pair_polynomial_comp N (true,true) (true,true)). Qed.

Example actual_cycle_cube : ((C ∘Nv C) ∘Nv C) ≈N IdN.
Proof.
  rewrite actual_cycle_square.
  exact (bool_pair_polynomial_comp C (true,true) (false,true)).
Qed.

Example native_unknown_parameters (u v r s : bool)
  : BoolPairPolynomialComp BoolPairNilpotentCode (u,v) (r,s) =
    (xorb (andb u r) (andb (andb v s) false),
     xorb (xorb (andb u s) (andb v r)) (andb (andb v s) false)).
Proof. reflexivity. Qed.

Example actual_unknown_sum p q
  : BoolPairSumN (BoolPairPolynomialN N p) (BoolPairPolynomialN N q) ≈N
    BoolPairPolynomialN N (BoolPairPolynomialSum p q).
Proof. exact (bool_pair_polynomial_sum N p q). Qed.

Example unique_product_coordinate p q
  : BoolPairPolynomialCoord N (BoolPairPolynomialN N p ∘Nv BoolPairPolynomialN N q) =
    BoolPairPolynomialComp (BoolPairEndEncode N) p q.
Proof. exact (bool_pair_polynomial_comp_coord N ltac:(discriminate) ltac:(discriminate) p q). Qed.

Example unique_sum_coordinate p q
  : BoolPairPolynomialCoord P (BoolPairSumN (BoolPairPolynomialN P p) (BoolPairPolynomialN P q)) =
    BoolPairPolynomialSum p q.
Proof. exact (bool_pair_polynomial_sum_coord P ltac:(discriminate) ltac:(discriminate) p q). Qed.

(* Scalar evaluation formulas do not require injective coordinates. *)
Example scalar_product p q
  : (BoolPairPolynomialN (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel) p ∘Nv
      BoolPairPolynomialN IdN q) ≈N
    BoolPairPolynomialN IdN (BoolPairPolynomialComp BoolPairEndId p q).
Proof. exact (bool_pair_polynomial_comp IdN p q). Qed.
