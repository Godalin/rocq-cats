From Cats Require Export Instance.Bool.CocyclePairCyclicSampling.
From Cats Require Import Instance.Bool.CocyclePairPolynomialArithmetic
 Instance.Bool.CocyclePairInvertibility Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural Cat.Isomorphism.

(** * Explicit Cyclic Coordinates for Conjugacy

    Keep the original cyclic bases and their adjugates. The companion
    coefficients are the original trace and determinant; no model structure
    or global action is selected. *)

(** * 共轭的显式循环坐标

    保留原循环基及其伴随；伴随标准形系数为原迹及行列式。
    不选择模型结构或全局作用。 *)

(** The first basis vector maps to the second; its next image uses the quadratic relation. *)

(** 首基向量映到次基向量，其再一次像由二次关系给出。 *)

Definition BoolPairCompanionCode (c : BoolPairEndCode) : BoolPairEndCode
  := ((false,true),(BoolPairEndDet c, BoolPairEndTrace c)).

(** The cyclic-basis intertwining equation itself does not require invertibility. *)

(** 循环基交织方程本身无需可逆性。 *)

Lemma bool_pair_cyclic_companion c
  : BoolPairEndComp c (BoolPairCyclicBasis c) =
    BoolPairEndComp (BoolPairCyclicBasis c) (BoolPairCompanionCode c).
Proof. destruct c as [[a b][e f]]. destruct a,b,e,f; reflexivity. Qed.

(** Two non-scalar coefficient maps with the same invariants share this explicit change of basis. *)

(** 不变量相同的两个非标量系数映射具有此显式换基。 *)

Lemma bool_pair_cyclic_between_code c d
  (Z : c <> BoolPairEndZero) (I : c <> BoolPairEndId)
  (T : BoolPairEndTrace c = BoolPairEndTrace d) (D : BoolPairEndDet c = BoolPairEndDet d)
  : BoolPairEndComp (BoolPairEndComp (BoolPairCyclicBasis d) (BoolPairEndAdj (BoolPairCyclicBasis c))) c =
    BoolPairEndComp d (BoolPairEndComp (BoolPairCyclicBasis d) (BoolPairEndAdj (BoolPairCyclicBasis c))).
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; vm_compute in *; intuition congruence.
Qed.

(** ** Original Actual Frames

    Non-scalarity enables the original basis inverse; original maps are
    compared in NatEq and never replaced by equality of their records. *)

(** ** 原实际坐标框架

    非标量性启用原基的逆；原映射按 NatEq 比较，不以其记录相等替代。 *)

Section Frames.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Z : BoolPairEndEncode a <> BoolPairEndZero) (I : BoolPairEndEncode a <> BoolPairEndId).
Let c := BoolPairCyclicBasis (BoolPairEndEncode a).

(** This explicit frame stores the original basis and the same original adjugate reverse. *)

(** 此显式框架存储原基及同一原伴随反向。 *)

Definition BoolPairCyclicFrameIso : @iso C BoolPairCocycleModel BoolPairCocycleModel.
Proof.
  exists (BoolPairEndDecode c).
  exact (cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF c)
    (BoolPairEndCoefficientF (BoolPairEndAdj c))
    (bool_pair_end_adj_l c (bool_pair_cyclic_basis_positive _ Z I))
    (bool_pair_end_adj_r c (bool_pair_cyclic_basis_positive _ Z I))).
Defined.

(** The supplied original map intertwines with its companion through this same frame. *)

(** 给定原映射通过同一框架与其伴随标准形交织。 *)

Lemma bool_pair_cyclic_frame_square
  : (a ∘Nv BoolPairCyclicFrameIso.1) ≈N
    (BoolPairCyclicFrameIso.1 ∘Nv BoolPairEndDecode (BoolPairCompanionCode (BoolPairEndEncode a))).
Proof.
  change ((a ∘Nv BoolPairEndDecode c) ≈N
    (BoolPairEndDecode c ∘Nv BoolPairEndDecode (BoolPairCompanionCode (BoolPairEndEncode a)))).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. repeat rewrite bool_pair_end_encode_decode.
  apply bool_pair_cyclic_companion.
Qed.

End Frames.

(** ** Comparison of Two Given Non-Scalar Maps

    Compose the two original frames, keeping their inverses in reverse order. *)

(** ** 两个给定非标量映射的比较

    复合两个原框架，保持反向按逆序复合。 *)

Section Between.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Za : BoolPairEndEncode a <> BoolPairEndZero) (Ia : BoolPairEndEncode a <> BoolPairEndId)
  (Zb : BoolPairEndEncode b <> BoolPairEndZero) (Ib : BoolPairEndEncode b <> BoolPairEndId).

(** The forward is target basis after source reverse; the stored reverse uses the opposite order. *)

(** 正向为目标基接源反向，所存逆使用相反次序。 *)

Definition BoolPairCyclicBetweenIso : @iso C BoolPairCocycleModel BoolPairCocycleModel
  := iso_trans (iso_symm (BoolPairCyclicFrameIso a Za Ia)) (BoolPairCyclicFrameIso b Zb Ib).

(** Equal original invariants make the selected forward intertwine the original actual maps. *)

(** 原不变量相等时，所选正向交织原实际映射。 *)

Lemma bool_pair_cyclic_between_square
  (T : BoolPairEndTrace (BoolPairEndEncode a) = BoolPairEndTrace (BoolPairEndEncode b))
  (D : BoolPairEndDet (BoolPairEndEncode a) = BoolPairEndDet (BoolPairEndEncode b))
  : (BoolPairCyclicBetweenIso.1 ∘Nv a) ≈N (b ∘Nv BoolPairCyclicBetweenIso.1).
Proof.
  change (((BoolPairEndDecode (BoolPairCyclicBasis (BoolPairEndEncode b)) ∘Nv
    BoolPairEndDecode (BoolPairEndAdj (BoolPairCyclicBasis (BoolPairEndEncode a)))) ∘Nv a) ≈N
    (b ∘Nv (BoolPairEndDecode (BoolPairCyclicBasis (BoolPairEndEncode b)) ∘Nv
    BoolPairEndDecode (BoolPairEndAdj (BoolPairCyclicBasis (BoolPairEndEncode a)))))).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. repeat rewrite bool_pair_end_encode_decode.
  exact (bool_pair_cyclic_between_code _ _ Za Ia T D).
Qed.

End Between.
