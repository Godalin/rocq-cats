From Cats Require Import Instance.Bool.CocyclePairPolynomialIntertwining
 Instance.Bool.CocyclePairPolynomialCoordinates Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel Instance.Bool.CocycleShear
 Cat.Core Cat.Functor.Core Cat.Natural Cat.Isomorphism.

Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition Q := BoolPairEndDecode ((false,false),(false,true)).
Definition Z := BoolPairEndDecode BoolPairEndZero.
Definition SwapIso : @iso (FctCat (Δ^op) SetCat@{Set Set _ _}) BoolPairCocycleModel BoolPairCocycleModel
  := BoolPairSwapAut.

Example swap_square : (SwapIso.1 ∘Nv P) ≈N (Q ∘Nv SwapIso.1).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. reflexivity.
Qed.

Example swap_other_square : (SwapIso.1 ∘Nv Q) ≈N (P ∘Nv SwapIso.1).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. reflexivity.
Qed.

Example source_commutes : (P ∘Nv Q) ≈N (Q ∘Nv P).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. reflexivity.
Qed.

Example actual_coordinate_transport
  : BoolPairPolynomialCoord Q P = BoolPairPolynomialCoord P Q.
Proof.
  exact (bool_pair_polynomial_coordinate_transport P Q Q P SwapIso swap_square swap_other_square
    source_commutes ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
Qed.

Example native_source_coordinate : BoolPairPolynomialCoord P Q = (true,true).
Proof. reflexivity. Qed.

Example native_target_coordinate : BoolPairPolynomialCoord Q P = (true,true).
Proof. reflexivity. Qed.

Example original_inverse_retained : SwapIso.2.1 = BoolPairSwapN.
Proof. reflexivity. Qed.

Example arbitrary_parameters p
  : (SwapIso.1 ∘Nv BoolPairPolynomialN P p) ≈N (BoolPairPolynomialN Q p ∘Nv SwapIso.1).
Proof. exact (bool_pair_polynomial_intertwine P Q SwapIso.1 swap_square p). Qed.

Example noninvertible_parameters p
  : (P ∘Nv BoolPairPolynomialN P p) ≈N (BoolPairPolynomialN P p ∘Nv P).
Proof. exact (bool_pair_polynomial_intertwine P P P (reflexivity _) p). Qed.

(* A zero intertwiner satisfies the comparison square but cannot recover coordinates. *)
Example zero_square : (Z ∘Nv IdN) ≈N (Z ∘Nv Z).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. reflexivity.
Qed.

Example zero_transport_does_not_preserve_coordinates
  : BoolPairPolynomialCoord P IdN <> BoolPairPolynomialCoord P Z.
Proof. discriminate. Qed.

Example actual_transport_rewrite
  : (BoolPairPolynomialN Q (BoolPairPolynomialCoord P Q) ∘Nv P) ≈N (P ∘Nv P).
Proof.
  rewrite (bool_pair_polynomial_transport P Q Q P SwapIso swap_square swap_other_square
    source_commutes ltac:(discriminate) ltac:(discriminate)). reflexivity.
Qed.
