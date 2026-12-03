From Cats Require Export Instance.Bool.CocyclePairPolynomialCoordinates.
From Cats Require Import Instance.Bool.CocyclePairCanonicalDecomposition
 Instance.Bool.CocyclePairDecomposition Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural Cat.Isomorphism.

(** * Polynomial Evaluation along Given Intertwiners

    Use each supplied map and comparison square directly. Coordinate
    preservation needs a supplied isomorphism, not a global action or
    equality of natural-transformation records. *)

(** * 沿给定交织映射的多项式求值

    直接使用各给定映射及比较方块。坐标保持需要给定同构，而非全局作用
    或自然变换记录相等。 *)

(** The same two coefficients intertwine even when the given map is not invertible. *)

(** 即使给定映射不可逆，同一两个系数的求值仍交织。 *)

Lemma bool_pair_polynomial_intertwine
  (a b h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : (h ∘Nv a) ≈N (b ∘Nv h)) p
  : (h ∘Nv BoolPairPolynomialN a p) ≈N (BoolPairPolynomialN b p ∘Nv h).
Proof.
  let C := constr:(FctCat (Δ^op) SetCat@{Set Set _ _}) in
  assert (L : (h ∘Nv IdN) ≈N (IdN ∘Nv h)) by
    (change (@HomEq C _ _ (@comp C _ _ _ h (@id C _)) (@comp C _ _ _ (@id C _) h));
     rewrite (@comp_id_r C), (@comp_id_l C); reflexivity).
  destruct p as [u v]. destruct u,v; cbn [BoolPairPolynomialN].
  - rewrite bool_pair_sum_postcompose, E, L.
    symmetry. exact (cocycle_pointwise_mul_precompose BoolPairMonoid BoolPairMonoid_IsCommMagma b IdN h).
  - exact L.
  - exact E.
  - apply (snd (bool_pair_end_code_eq_iff _ _)).
    repeat rewrite bool_pair_end_encode_comp. repeat rewrite bool_pair_end_encode_decode.
    destruct (BoolPairEndEncode h) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** ** Coordinates across a Supplied Isomorphism

    The given square compares two actual maps; cancellation uses the same
    original isomorphism and its stored inverse. No new inverse is selected. *)

(** ** 跨给定同构的坐标

    给定方块比较两个实际映射；消去使用同一原同构及其所存逆，不另选逆。 *)

Section Coordinates.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a b k l : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (i : @iso C BoolPairCocycleModel BoolPairCocycleModel)
  (E : (i.1 ∘Nv a) ≈N (b ∘Nv i.1))
  (K : (i.1 ∘Nv k) ≈N (l ∘Nv i.1))
  (H : (a ∘Nv k) ≈N (k ∘Nv a))
  (Za : BoolPairEndEncode a <> BoolPairEndZero) (Ia : BoolPairEndEncode a <> BoolPairEndId)
  (Zb : BoolPairEndEncode b <> BoolPairEndZero) (Ib : BoolPairEndEncode b <> BoolPairEndId).

(** The same polynomial coordinates reconstruct the given target map. *)

(** 同一多项式坐标重构给定目标映射。 *)

Lemma bool_pair_polynomial_transport
  : BoolPairPolynomialN b (BoolPairPolynomialCoord a k) ≈N l.
Proof.
  apply (@iso_cancel_r C _ _ _ i).
  change ((BoolPairPolynomialN b (BoolPairPolynomialCoord a k) ∘Nv i.1) ≈N (l ∘Nv i.1)).
  rewrite <- (bool_pair_polynomial_intertwine a b i.1 E).
  rewrite (bool_pair_polynomial_reconstruct a Za Ia k H). exact K.
Qed.

(** The target's computed coordinates equal the source's original coordinates. *)

(** 目标的计算坐标等于源的原坐标。 *)

Lemma bool_pair_polynomial_coordinate_transport
  : BoolPairPolynomialCoord b l = BoolPairPolynomialCoord a k.
Proof.
  rewrite <- (bool_pair_polynomial_coord_proper b b (reflexivity b) _ _ bool_pair_polynomial_transport).
  exact (bool_pair_polynomial_coord b Zb Ib _).
Qed.

End Coordinates.
