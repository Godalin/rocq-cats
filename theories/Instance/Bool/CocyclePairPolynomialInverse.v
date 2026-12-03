From Cats Require Export Instance.Bool.CocyclePairPolynomialArithmetic.
From Cats Require Import Instance.Bool.CocyclePairPolynomialCoordinates
 Instance.Bool.CocyclePairInvertibility Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Determinants and Inverses in Boolean Polynomial Coordinates

    Compute with the original coefficient matrix and retain the existing
    actual inverse witness. Neither non-scalar nor invertible base maps
    are needed; only the evaluated polynomial must have positive norm. *)

(** * Boolean 多项式坐标中的行列式及逆

    使用原系数矩阵计算并保留已有实际逆见证。不要求基映射非标量或可逆，
    仅要求求值多项式的范数为真。 *)

(** The original determinant evaluated on the two Boolean coefficients. *)

(** 在两个 Boolean 系数上求值原行列式。 *)

Definition BoolPairPolynomialNorm (c : BoolPairEndCode) (p : bool * bool) : bool
  := let '(u,v) := p in
     xorb (xorb u (andb (andb u v) (BoolPairEndTrace c))) (andb v (BoolPairEndDet c)).

(** Adjugation retains the linear coefficient and adds its trace to the constant. *)

(** 伴随保留一次系数，并将其乘迹加到常数项。 *)

Definition BoolPairPolynomialAdj (c : BoolPairEndCode) (p : bool * bool) : bool * bool
  := let '(u,v) := p in (xorb u (andb v (BoolPairEndTrace c)), v).

(** Norm is the original coefficient determinant, including scalar bases. *)

(** 范数即原系数行列式，包含标量基映射。 *)

Lemma bool_pair_polynomial_code_det c p
  : BoolPairEndDet (BoolPairPolynomialCode c p) = BoolPairPolynomialNorm c p.
Proof.
  destruct c as [[a b][e f]], p as [u v]. destruct a,b,e,f,u,v; reflexivity.
Qed.

(** Polynomial adjugation evaluates to the same original matrix adjugate. *)

(** 多项式伴随求值为同一原矩阵伴随。 *)

Lemma bool_pair_polynomial_code_adj c p
  : BoolPairPolynomialCode c (BoolPairPolynomialAdj c p) = BoolPairEndAdj (BoolPairPolynomialCode c p).
Proof.
  destruct c as [[a b][e f]], p as [u v]. destruct a,b,e,f,u,v; reflexivity.
Qed.

(** ** The Existing Actual Inverse

    Keep the supplied forward map; reuse its accepted determinant criterion
    and stored decoded adjugate rather than constructing another inverse. *)

(** ** 已有实际逆

    保留给定正向映射；复用已接收行列式判据及所存解码伴随，不另构造逆。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (p : bool * bool).

(** The actual map has exactly the computed norm as determinant. *)

(** 实际映射的行列式恰为计算范数。 *)

Lemma bool_pair_polynomial_det
  : BoolPairEndDet (BoolPairEndEncode (BoolPairPolynomialN a p)) =
    BoolPairPolynomialNorm (BoolPairEndEncode a) p.
Proof. rewrite bool_pair_polynomial_encode. apply bool_pair_polynomial_code_det. Qed.

(** An actual inverse exists exactly when this explicit Boolean norm is true. *)

(** 实际逆存在恰好等价于此显式 Boolean 范数为真。 *)

Lemma bool_pair_polynomial_invertible_iff
  : is_cocycle_homotopy_equiv (BoolPairPolynomialN a p) ↔
    BoolPairPolynomialNorm (BoolPairEndEncode a) p = true.
Proof. rewrite bool_pair_end_invertible_iff, bool_pair_polynomial_det. reflexivity. Qed.

(** Reuse the original inverse data, with the same supplied forward action. *)

(** 复用原逆数据及同一给定正向作用。 *)

Definition bool_pair_polynomial_inverse
  (D : BoolPairPolynomialNorm (BoolPairEndEncode a) p = true)
  : is_cocycle_homotopy_equiv (BoolPairPolynomialN a p)
  := bool_pair_end_inverse (BoolPairPolynomialN a p) (eq_trans bool_pair_polynomial_det D).

(** The stored reverse is natively the original decoded adjugate. *)

(** 所存反向原生地就是原解码伴随。 *)

Lemma bool_pair_polynomial_inverse_map D
  : (bool_pair_polynomial_inverse D).1 =
    BoolPairEndDecode (BoolPairEndAdj (BoolPairEndEncode (BoolPairPolynomialN a p))).
Proof. reflexivity. Qed.

(** Compare that same reverse with polynomial evaluation only in specified NatEq. *)

(** 仅按指定 NatEq 比较同一反向及多项式求值。 *)

Lemma bool_pair_polynomial_inverse_eval D
  : (bool_pair_polynomial_inverse D).1 ≈N
    BoolPairPolynomialN a (BoolPairPolynomialAdj (BoolPairEndEncode a) p).
Proof.
  rewrite bool_pair_polynomial_inverse_map.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite bool_pair_end_encode_decode, !bool_pair_polynomial_encode.
  symmetry. apply bool_pair_polynomial_code_adj.
Qed.

(** Any independently supplied actual inverse has the same specified reverse action. *)

(** 任意独立给定实际逆具有同一指定反向作用。 *)

Lemma bool_pair_polynomial_inverse_selected D
  (K : is_cocycle_homotopy_equiv (BoolPairPolynomialN a p))
  : (bool_pair_polynomial_inverse D).1 ≈N K.1.
Proof. apply bool_pair_end_inverse_unique. Qed.

End Actual.
