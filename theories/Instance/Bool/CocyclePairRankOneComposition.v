From Cats Require Export Instance.Bool.CocyclePairImageDirections.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits Cat.Core Cat.Functor.Core Cat.Natural.

(** * Composing Rank-One Boolean-Pair Maps

    The original left projection evaluated on the right image direction
    gives the intervening Boolean scalar. This finite-model calculation
    preserves the original factors and uses existing actual-map recovery. *)

(** * 秩一 Boolean 对映射的复合

    原左投影在右像方向上的值给出中间 Boolean 标量。
    此有限模型计算保留原分解因子，并使用已有实际映射恢复。 *)

(** Evaluate the original projection of the left map on the right image direction. *)

(** 在右像方向上求原左映射投影的值。 *)

Definition BoolPairRankOneInteraction (c d : BoolPairEndCode) : bool
  := fst (BoolPairEndApply (BoolPairEndAdj (BoolPairEndRight c)) (BoolPairImageDirection d)).

(** This is the original projection after the original inclusion on the nonzero generator. *)

(** 此值是原投影复合原包含在非零生成元上的值。 *)

Lemma bool_pair_rank_one_interaction_value (c d : BoolPairEndCode)
  (Hd : BoolPairEndRank d = PairRankOne)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((BoolPairRankOneProjectionN c ∘Nv BoolPairRankOneInclusionN d) 2
        (two_cocycle_triangle_resp (M := BoolS_Monoid) true))
    = BoolPairRankOneInteraction c d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hd; try discriminate Hd; reflexivity.
Qed.

(** The scalar distinguishes rank-one survival from a zero composite. *)

(** 此标量区分秩一保留与零复合。 *)

Lemma bool_pair_rank_one_comp_rank (c d : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne) (Hd : BoolPairEndRank d = PairRankOne)
  : BoolPairEndRank (BoolPairEndComp c d) =
    if BoolPairRankOneInteraction c d then PairRankOne else PairRankZero.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hd; try discriminate Hc; try discriminate Hd; reflexivity.
Qed.

(** A surviving composite has the original left image direction. *)

(** 非零复合具有原左像方向。 *)

Lemma bool_pair_rank_one_comp_direction (c d : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne) (Hd : BoolPairEndRank d = PairRankOne)
  (H : BoolPairRankOneInteraction c d = true)
  : BoolPairImageDirection (BoolPairEndComp c d) = BoolPairImageDirection c.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hd,H; try discriminate Hc;
    try discriminate Hd; try discriminate H; reflexivity.
Qed.

(** The composite code is zero exactly when the scalar vanishes. *)

(** 复合编码为零当且仅当此标量为零。 *)

Lemma bool_pair_rank_one_comp_zero_iff (c d : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne) (Hd : BoolPairEndRank d = PairRankOne)
  : BoolPairEndComp c d = BoolPairEndZero ↔ BoolPairRankOneInteraction c d = false.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hd; try discriminate Hc; try discriminate Hd;
    cbn; split; intro H; try discriminate H; reflexivity.
Qed.

(** Self-composition is either the original code or zero, not an arbitrary representative. *)

(** 自复合为原编码或零，而非任意代表。 *)

Lemma bool_pair_rank_one_square (c : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne)
  : BoolPairEndComp c c = if BoolPairRankOneInteraction c c then c else BoolPairEndZero.
Proof.
  destruct c as [[a b][e f]]. destruct a,b,e,f; cbn in Hc; try discriminate Hc; reflexivity.
Qed.

(** ** Original Actual Maps

    Transport only through the accepted encode/decode laws in NatEq. *)

(** ** 原实际映射

    仅通过已接收的编码/解码规律按 NatEq 运输。 *)

Section Actual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  (Hb : BoolPairEndRank (BoolPairEndEncode b) = PairRankOne).

(** The scalar is an exact zero test for actual composition. *)

(** 此标量是实际复合的精确零判据。 *)

Lemma bool_pair_rank_one_actual_comp_zero_iff
  : ((a ∘Nv b) ≈N BoolPairEndDecode BoolPairEndZero) ↔
    BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode b) = false.
Proof.
  rewrite bool_pair_end_code_eq_iff, bool_pair_end_encode_comp, bool_pair_end_encode_decode.
  exact (bool_pair_rank_one_comp_zero_iff _ _ Ha Hb).
Qed.

(** A surviving actual composite retains the left map's image direction. *)

(** 非零实际复合保留左映射的像方向。 *)

Lemma bool_pair_rank_one_actual_comp_direction
  (H : BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode b) = true)
  : BoolPairImageDirection (BoolPairEndEncode (a ∘Nv b)) =
    BoolPairImageDirection (BoolPairEndEncode a).
Proof. rewrite bool_pair_end_encode_comp. exact (bool_pair_rank_one_comp_direction _ _ Ha Hb H). Qed.

End Actual.

(** Every original rank-one actual map is idempotent or square-zero, according to its scalar. *)

(** 每个原秩一实际映射按其标量为幂等或平方零。 *)

Lemma bool_pair_rank_one_actual_square (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  : (a ∘Nv a) ≈N
    (if BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a)
     then a else BoolPairEndDecode BoolPairEndZero).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite bool_pair_end_encode_comp, (bool_pair_rank_one_square _ Ha).
  destruct (BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a));
    [reflexivity | symmetry; apply bool_pair_end_encode_decode].
Qed.
