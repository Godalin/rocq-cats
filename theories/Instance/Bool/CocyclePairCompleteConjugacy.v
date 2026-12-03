From Cats Require Export Instance.Bool.CocyclePairInvertibleConjugacyCriterion.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.

(** * Six Conjugacy Representatives for All Boolean-Pair Self-Maps

    Combine the accepted zero, rank-one and invertible cases. All selectors
    are native finite data; actual comparisons retain the original maps. *)

(** * 全部 Boolean 对自映射的六个共轭代表

    合并已接收的零、秩一及可逆情形。选择器均为原生有限数据；
    实际比较保留原映射。 *)

(** Select the accepted representative at the original native rank. *)

(** 按原生秩选择已接收代表。 *)

Definition BoolPairConjugacyNormal (c : BoolPairEndCode) : BoolPairEndCode
  := match BoolPairEndRank c with
     | PairRankZero => BoolPairEndZero
     | PairRankOne => if BoolPairRankOneInteraction c c
                      then BoolPairEndProjection else BoolPairNilpotentCode
     | PairRankTwo => BoolPairInvertibleNormal c
     end.

(** Reuse the accepted coordinate change at each nonzero rank. *)

(** 在每个非零秩复用已接收坐标变换。 *)

Definition BoolPairConjugator (c : BoolPairEndCode) : BoolPairEndCode
  := match BoolPairEndRank c with
     | PairRankZero => BoolPairEndId
     | PairRankOne => BoolPairRankOneConjugator c
     | PairRankTwo => BoolPairInvertibleConjugator c
     end.

(** Every selected change is invertible. *)

(** 每个所选变换都可逆。 *)

Lemma bool_pair_conjugator_positive c : BoolPairEndDet (BoolPairConjugator c) = true.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** Native normalization uses precisely the selected adjugate. *)

(** 原生标准化恰使用所选伴随。 *)

Lemma bool_pair_conjugacy_normalize c
  : BoolPairEndComp (BoolPairEndComp (BoolPairConjugator c) c)
      (BoolPairEndAdj (BoolPairConjugator c)) = BoolPairConjugacyNormal c.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** The normal selector is stable on its representatives. *)

(** 标准选择器在其代表上稳定。 *)

Lemma bool_pair_conjugacy_normal_idempotent c
  : BoolPairConjugacyNormal (BoolPairConjugacyNormal c) = BoolPairConjugacyNormal c.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** Any invertible coordinate change preserves the same native representative. *)

(** 任意可逆坐标变换都保持同一原生代表。 *)

Lemma bool_pair_conjugacy_normal_invariant (c q : BoolPairEndCode)
  (Hq : BoolPairEndDet q = true)
  : BoolPairConjugacyNormal (BoolPairEndComp (BoolPairEndComp q c) (BoolPairEndAdj q)) =
    BoolPairConjugacyNormal c.
Proof.
  destruct c as [[a b][e f]], q as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hq; try discriminate Hq; reflexivity.
Qed.

(** Pass through the common representative, retaining both selected changes. *)

(** 经共同代表，保留两个所选变换。 *)

Definition BoolPairConjugacyBetween (c d : BoolPairEndCode) : BoolPairEndCode
  := BoolPairEndComp (BoolPairEndAdj (BoolPairConjugator d)) (BoolPairConjugator c).

(** The between-map change is always invertible. *)

(** 映射间变换始终可逆。 *)

Lemma bool_pair_conjugacy_between_positive (c d : BoolPairEndCode)
  : BoolPairEndDet (BoolPairConjugacyBetween c d) = true.
Proof. destruct c as [[a b][e f]], d as [[g h][i j]]. destruct a,b,e,f,g,h,i,j; reflexivity. Qed.

(** Equal representatives yield the original target code by conjugation. *)

(** 代表相等时，共轭得到原目标编码。 *)

Lemma bool_pair_conjugacy_between_normal (c d : BoolPairEndCode)
  (E : BoolPairConjugacyNormal c = BoolPairConjugacyNormal d)
  : BoolPairEndComp (BoolPairEndComp (BoolPairConjugacyBetween c d) c)
      (BoolPairEndAdj (BoolPairConjugacyBetween c d)) = d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in E; try discriminate E; reflexivity.
Qed.

(** Every normal code is one of the six displayed representatives. *)

(** 每个标准编码都是所示六个代表之一。 *)

Lemma bool_pair_conjugacy_normal_cases c
  : BoolPairConjugacyNormal c = BoolPairEndZero ∨
    BoolPairConjugacyNormal c = BoolPairEndProjection ∨
    BoolPairConjugacyNormal c = BoolPairNilpotentCode ∨
    BoolPairConjugacyNormal c = BoolPairEndId ∨
    BoolPairConjugacyNormal c = ((false,true),(true,false)) ∨
    BoolPairConjugacyNormal c = ((false,true),(true,true)).
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; cbn; auto 6. Qed.

(** ** Original Actual Maps and Given Inverses

    Inverse uniqueness compares a supplied reverse with the adjugate only
    by NatEq; it does not replace the supplied isomorphism. *)

(** ** 原实际映射及给定逆

    逆唯一性仅按 NatEq 比较给定反向与伴随，并不替换给定同构。 *)

Section Actual.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let q := BoolPairConjugacyBetween (BoolPairEndEncode a) (BoolPairEndEncode b).

(** Store the explicit between-map coordinate change and its same adjugate. *)

(** 存储显式映射间坐标变换及其同一伴随。 *)

Definition BoolPairConjugacyBetweenIso : @iso C BoolPairCocycleModel BoolPairCocycleModel.
Proof.
  exists (BoolPairEndDecode q).
  exact (cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF q)
    (BoolPairEndCoefficientF (BoolPairEndAdj q))
    (bool_pair_end_adj_l q (bool_pair_conjugacy_between_positive _ _))
    (bool_pair_end_adj_r q (bool_pair_conjugacy_between_positive _ _))).
Defined.

(** Equal normal representatives conjugate the original actual map to the original target. *)

(** 标准代表相等时，原实际映射共轭到原目标。 *)

Lemma bool_pair_conjugacy_between_actual
  (E : BoolPairConjugacyNormal (BoolPairEndEncode a) =
       BoolPairConjugacyNormal (BoolPairEndEncode b))
  : @fmap _ _ (EndMonoidConjugationF BoolPairConjugacyBetweenIso) tt tt a ≈N b.
Proof.
  rewrite (@end_monoid_conjugation_map C _ _ BoolPairConjugacyBetweenIso a).
  change (((BoolPairEndDecode q ∘Nv a) ∘Nv BoolPairEndDecode (BoolPairEndAdj q)) ≈N b).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_end_encode_comp, !bool_pair_end_encode_decode.
  exact (bool_pair_conjugacy_between_normal _ _ E).
Qed.

(** Any given actual coordinate isomorphism preserves the native representative. *)

(** 任意给定实际坐标同构均保持原生代表。 *)

Lemma bool_pair_conjugacy_actual_normal
  (i : @iso C BoolPairCocycleModel BoolPairCocycleModel)
  : BoolPairConjugacyNormal (BoolPairEndEncode
      (@fmap _ _ (EndMonoidConjugationF i) tt tt a)) =
    BoolPairConjugacyNormal (BoolPairEndEncode a).
Proof.
  rewrite bool_pair_actual_conjugation_code.
  apply bool_pair_conjugacy_normal_invariant.
  exact (bool_pair_end_inverse_det i.1 (cocycle_is_iso_homotopy_equiv i.1 i.2)).
Qed.

(** Conjugacy of all actual self-maps is exactly equality of their normal representatives. *)

(** 全部实际自映射共轭恰为标准代表相等。 *)

Lemma bool_pair_actual_conjugacy_iff
  : (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
      @fmap _ _ (EndMonoidConjugationF i) tt tt a ≈N b) ↔
    BoolPairConjugacyNormal (BoolPairEndEncode a) =
    BoolPairConjugacyNormal (BoolPairEndEncode b).
Proof.
  split.
  - intros [i E]. pose proof (bool_pair_conjugacy_actual_normal i) as F.
    pose proof (bool_pair_end_encode_proper _ _ E) as G.
    cbn zeta in F. rewrite G in F. symmetry. exact F.
  - intro E. exists BoolPairConjugacyBetweenIso. exact (bool_pair_conjugacy_between_actual E).
Qed.

End Actual.
