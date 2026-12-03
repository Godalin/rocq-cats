From Cats Require Import Instance.Bool.CocyclePairCyclicConjugacy
 Instance.Bool.CocyclePairPolynomialIntertwining Instance.Bool.CocyclePairPolynomialCoordinates
 Instance.Bool.CocyclePairPolynomialArithmetic Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.

Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition R := BoolPairEndDecode ((false,false),(true,true)).
Definition FrameP := BoolPairCyclicFrameIso P ltac:(discriminate) ltac:(discriminate).
Definition Between := BoolPairCyclicBetweenIso P R ltac:(discriminate) ltac:(discriminate)
  ltac:(discriminate) ltac:(discriminate).

Example native_frame_forward : FrameP.1 = BoolPairEndDecode ((true,true),(true,false)).
Proof. reflexivity. Qed.
Example native_frame_reverse : FrameP.2.1 = BoolPairEndDecode ((false,true),(true,true)).
Proof. reflexivity. Qed.

Example native_between_forward : BoolPairEndEncode Between.1 = ((true,true),(true,false)).
Proof. reflexivity. Qed.
Example native_between_reverse : BoolPairEndEncode Between.2.1 = ((false,true),(true,true)).
Proof. reflexivity. Qed.

Example different_selected_directions : ¬ Between.1 ≈N Between.2.1.
Proof.
  intro E. apply (fst (bool_pair_end_code_eq_iff _ _)) in E. discriminate E.
Qed.

Example actual_square : (Between.1 ∘Nv P) ≈N (R ∘Nv Between.1).
Proof.
  exact (bool_pair_cyclic_between_square P R ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl).
Qed.

Example actual_polynomial_square p
  : (Between.1 ∘Nv BoolPairPolynomialN P p) ≈N (BoolPairPolynomialN R p ∘Nv Between.1).
Proof. exact (bool_pair_polynomial_intertwine P R Between.1 actual_square p). Qed.

Example native_reverse_triangle
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (Between.2.1 2 (two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false))) = (false,true).
Proof. reflexivity. Qed.

Example native_forward_triangle
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (Between.1 2 (two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false))) = (true,true).
Proof. reflexivity. Qed.

Example inverse_order_native
  : BoolPairEndEncode (Between.2.1 ∘Nv Between.1) = BoolPairEndId.
Proof. reflexivity. Qed.
Example other_inverse_order_native
  : BoolPairEndEncode (Between.1 ∘Nv Between.2.1) = BoolPairEndId.
Proof. reflexivity. Qed.

Example actual_rewrite
  : ((Between.1 ∘Nv P) ∘Nv P) ≈N ((R ∘Nv Between.1) ∘Nv P).
Proof. rewrite actual_square. reflexivity. Qed.

(* The coefficient square still exists for scalars, but their cyclic basis is singular. *)
Example scalar_basis_singular : BoolPairEndDet (BoolPairCyclicBasis BoolPairEndId) = false.
Proof. reflexivity. Qed.
