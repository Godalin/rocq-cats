From Cats Require Export Instance.Bool.CocyclePairRankOneConjugacy.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.

(** * The Exact Rank-One Conjugacy Criterion

    Compare the two self-interaction flags. Keep an explicit coordinate
    change and its adjugate, using specified equality throughout. *)

(** * 精确秩一共轭判据

    比较两个自交互标志。保留显式坐标变换及其伴随，始终使用指定相等。 *)

(** Pass through the accepted common normal form. *)

(** 经由已接收的共同标准形。 *)

Definition BoolPairRankOneBetween (c d : BoolPairEndCode) : BoolPairEndCode
  := BoolPairEndComp (BoolPairEndAdj (BoolPairRankOneConjugator d)) (BoolPairRankOneConjugator c).

(** The between-map coordinate change is invertible. *)

(** 映射间坐标变换可逆。 *)

Lemma bool_pair_rank_one_between_positive (c d : BoolPairEndCode)
  : BoolPairEndDet (BoolPairRankOneBetween c d) = true.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]]. destruct a,b,e,f,g,h,i,j; reflexivity.
Qed.

(** Equal flags give the original target code after conjugation. *)

(** 标志相等时，共轭后得到原目标编码。 *)

Lemma bool_pair_rank_one_between_normal (c d : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne) (Hd : BoolPairEndRank d = PairRankOne)
  (E : BoolPairRankOneInteraction c c = BoolPairRankOneInteraction d d)
  : BoolPairEndComp (BoolPairEndComp (BoolPairRankOneBetween c d) c)
      (BoolPairEndAdj (BoolPairRankOneBetween c d)) = d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hd,E; try discriminate Hc;
    try discriminate Hd; try discriminate E; reflexivity.
Qed.

(** Invertible conjugation preserves the self-interaction flag. *)

(** 可逆共轭保持自交互标志。 *)

Lemma bool_pair_rank_one_conjugacy_flag (c q : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne) (Hq : BoolPairEndDet q = true)
  : let d := BoolPairEndComp (BoolPairEndComp q c) (BoolPairEndAdj q) in
    BoolPairRankOneInteraction d d = BoolPairRankOneInteraction c c.
Proof.
  destruct c as [[a b][e f]], q as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hq; try discriminate Hc; try discriminate Hq; reflexivity.
Qed.

(** ** Original Actual Maps and Given Inverses

    Inverse uniqueness compares a supplied reverse with the adjugate only
    by NatEq; it does not replace the supplied isomorphism. *)

(** ** 原实际映射及给定逆

    逆唯一性仅按 NatEq 比较给定反向与伴随，并不替换给定同构。 *)

Section Actual.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let q := BoolPairRankOneBetween (BoolPairEndEncode a) (BoolPairEndEncode b).

(** Store the explicit between-map coordinate change and its same adjugate. *)

(** 存储显式映射间坐标变换及其同一伴随。 *)

Definition BoolPairRankOneBetweenIso : @iso C BoolPairCocycleModel BoolPairCocycleModel.
Proof.
  exists (BoolPairEndDecode q).
  exact (cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF q)
    (BoolPairEndCoefficientF (BoolPairEndAdj q))
    (bool_pair_end_adj_l q (bool_pair_rank_one_between_positive _ _))
    (bool_pair_end_adj_r q (bool_pair_rank_one_between_positive _ _))).
Defined.

(** Equal flags conjugate the original actual map to the original target. *)

(** 标志相等时，原实际映射共轭到原目标。 *)

Lemma bool_pair_rank_one_between_actual
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  (Hb : BoolPairEndRank (BoolPairEndEncode b) = PairRankOne)
  (E : BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a) =
       BoolPairRankOneInteraction (BoolPairEndEncode b) (BoolPairEndEncode b))
  : @fmap _ _ (EndMonoidConjugationF BoolPairRankOneBetweenIso) tt tt a ≈N b.
Proof.
  rewrite (@end_monoid_conjugation_map C _ _ BoolPairRankOneBetweenIso a).
  change (((BoolPairEndDecode q ∘Nv a) ∘Nv BoolPairEndDecode (BoolPairEndAdj q)) ≈N b).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_end_encode_comp, !bool_pair_end_encode_decode.
  exact (bool_pair_rank_one_between_normal _ _ Ha Hb E).
Qed.

(** Any supplied actual coordinate isomorphism preserves the flag. *)

(** 任意给定实际坐标同构都保持此标志。 *)

Lemma bool_pair_rank_one_actual_flag
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  (i : @iso C BoolPairCocycleModel BoolPairCocycleModel)
  : let d := @fmap _ _ (EndMonoidConjugationF i) tt tt a in
    BoolPairRankOneInteraction (BoolPairEndEncode d) (BoolPairEndEncode d) =
    BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a).
Proof.
  pose (Hi := cocycle_is_iso_homotopy_equiv i.1 i.2).
  pose proof (bool_pair_end_inverse_det i.1 Hi) as D.
  pose proof (bool_pair_end_inverse_unique i.1 Hi D) as U.
  change (BoolPairEndDecode (BoolPairEndAdj (BoolPairEndEncode i.1)) ≈N i.2.1) in U.
  pose proof (bool_pair_end_encode_proper _ _ U) as V.
  rewrite bool_pair_end_encode_decode in V.
  cbn zeta. rewrite (@end_monoid_conjugation_map C _ _ i a).
  change (BoolPairRankOneInteraction (BoolPairEndEncode ((i.1 ∘Nv a) ∘Nv i.2.1))
    (BoolPairEndEncode ((i.1 ∘Nv a) ∘Nv i.2.1)) =
    BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a)).
  rewrite !bool_pair_end_encode_comp, <- V.
  exact (bool_pair_rank_one_conjugacy_flag _ _ Ha D).
Qed.

(** Conjugacy of rank-one actual maps is exactly equality of their two flags. *)

(** 秩一实际映射共轭恰为两个标志相等。 *)

Lemma bool_pair_rank_one_actual_conjugacy_iff
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  (Hb : BoolPairEndRank (BoolPairEndEncode b) = PairRankOne)
  : (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
      @fmap _ _ (EndMonoidConjugationF i) tt tt a ≈N b) ↔
    BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a) =
    BoolPairRankOneInteraction (BoolPairEndEncode b) (BoolPairEndEncode b).
Proof.
  split.
  - intros [i E]. pose proof (bool_pair_rank_one_actual_flag Ha i) as F.
    pose proof (bool_pair_end_encode_proper _ _ E) as G.
    cbn zeta in F. rewrite G in F. symmetry. exact F.
  - intro E. exists BoolPairRankOneBetweenIso. exact (bool_pair_rank_one_between_actual Ha Hb E).
Qed.

End Actual.
