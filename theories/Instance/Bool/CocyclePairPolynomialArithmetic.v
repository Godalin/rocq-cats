From Cats Require Export Instance.Bool.CocyclePairPolynomialCoordinates.
From Cats Require Import Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Arithmetic of the Two Original Boolean Coordinates

    Explicit finite formulas compare with actual operations; no code algebra
    or default structure is assembled. Scalar formulas remain valid even
    though only non-scalar coordinates are unique. *)

(** * 两个原 Boolean 坐标的算术

    显式有限公式与实际运算比较，不装配编码代数或默认结构。
    标量公式仍成立，尽管仅非标量坐标唯一。 *)

(** The original coefficient matrix's diagonal sum in Boolean arithmetic. *)

(** 原系数矩阵在 Boolean 算术中的对角和。 *)

Definition BoolPairEndTrace (c : BoolPairEndCode) : bool
  := xorb (fst (fst c)) (snd (snd c)).

(** Add the two original parameter pairs componentwise. *)

(** 对两个原参数对逐坐标相加。 *)

Definition BoolPairPolynomialSum (p q : bool * bool) : bool * bool
  := (xorb (fst p) (fst q), xorb (snd p) (snd q)).

(** Reduce the product using the original matrix's trace and determinant.
    The first coefficient multiplies identity; the second multiplies the map. *)

(** 用原矩阵的迹和行列式约化乘积；首系数乘恒等，次系数乘原映射。 *)

Definition BoolPairPolynomialComp (c : BoolPairEndCode) (p q : bool * bool) : bool * bool
  := let '(u,v) := p in let '(r,s) := q in
     let vs := andb v s in
     (xorb (andb u r) (andb vs (BoolPairEndDet c)),
      xorb (xorb (andb u s) (andb v r)) (andb vs (BoolPairEndTrace c))).

(** The quadratic matrix relation holds without a non-scalar assumption. *)

(** 二次矩阵关系无需非标量假设。 *)

Lemma bool_pair_end_quadratic c
  : BoolPairEndComp c c = BoolPairPolynomialCode c (BoolPairEndDet c, BoolPairEndTrace c).
Proof. destruct c as [[a b][e f]]. destruct a,b,e,f; reflexivity. Qed.

(** Parameter addition evaluates to the original coefficient xor. *)

(** 参数加法求值为原系数异或。 *)

Lemma bool_pair_polynomial_code_sum c p q
  : BoolPairPolynomialCode c (BoolPairPolynomialSum p q) =
    BoolPairEndXor (BoolPairPolynomialCode c p) (BoolPairPolynomialCode c q).
Proof.
  destruct c as [[a b][e f]], p as [u v], q as [r s].
  destruct a,b,e,f,u,v,r,s; reflexivity.
Qed.

(** Parameter multiplication evaluates to the original ordered composition. *)

(** 参数乘法求值为原有序复合。 *)

Lemma bool_pair_polynomial_code_comp c p q
  : BoolPairPolynomialCode c (BoolPairPolynomialComp c p q) =
    BoolPairEndComp (BoolPairPolynomialCode c p) (BoolPairPolynomialCode c q).
Proof.
  destruct c as [[a b][e f]], p as [u v], q as [r s].
  destruct a,b,e,f,u,v,r,s; reflexivity.
Qed.

(** ** Comparison with Actual Maps

    Keep the supplied map and its original pointwise and composition operations.
    Only specified equality is transported. *)

(** ** 与实际映射比较

    保留给定映射及其原点态和、复合运算，仅运输指定相等。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).

(** Actual sum follows the explicit Boolean sum formula. *)

(** 实际和遵循显式 Boolean 和公式。 *)

Lemma bool_pair_polynomial_sum p q
  : BoolPairSumN (BoolPairPolynomialN a p) (BoolPairPolynomialN a q) ≈N
    BoolPairPolynomialN a (BoolPairPolynomialSum p q).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_sum_encode.
  repeat rewrite bool_pair_polynomial_encode. symmetry. apply bool_pair_polynomial_code_sum.
Qed.

(** Actual composition follows the formula with the same original coefficients. *)

(** 实际复合遵循使用同一原系数的公式。 *)

Lemma bool_pair_polynomial_comp p q
  : (BoolPairPolynomialN a p ∘Nv BoolPairPolynomialN a q) ≈N
    BoolPairPolynomialN a (BoolPairPolynomialComp (BoolPairEndEncode a) p q).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_polynomial_encode. symmetry. apply bool_pair_polynomial_code_comp.
Qed.

(** Recover the actual sum's unique coefficients only when the map is non-scalar. *)

(** 仅当映射非标量时恢复实际和的唯一系数。 *)

Lemma bool_pair_polynomial_sum_coord
  (Z : BoolPairEndEncode a <> BoolPairEndZero) (I : BoolPairEndEncode a <> BoolPairEndId) p q
  : BoolPairPolynomialCoord a (BoolPairSumN (BoolPairPolynomialN a p) (BoolPairPolynomialN a q)) =
    BoolPairPolynomialSum p q.
Proof.
  rewrite (bool_pair_polynomial_coord_proper a a (reflexivity a) _ _ (bool_pair_polynomial_sum p q)).
  exact (bool_pair_polynomial_coord a Z I _).
Qed.

(** Recover the actual composite's unique coefficients under the same weak assumptions. *)

(** 在同样的弱假设下恢复实际复合的唯一系数。 *)

Lemma bool_pair_polynomial_comp_coord
  (Z : BoolPairEndEncode a <> BoolPairEndZero) (I : BoolPairEndEncode a <> BoolPairEndId) p q
  : BoolPairPolynomialCoord a (BoolPairPolynomialN a p ∘Nv BoolPairPolynomialN a q) =
    BoolPairPolynomialComp (BoolPairEndEncode a) p q.
Proof.
  rewrite (bool_pair_polynomial_coord_proper a a (reflexivity a) _ _ (bool_pair_polynomial_comp p q)).
  exact (bool_pair_polynomial_coord a Z I _).
Qed.

End Actual.
