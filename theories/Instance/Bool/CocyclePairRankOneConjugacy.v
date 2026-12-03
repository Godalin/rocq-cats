From Cats Require Export Instance.Bool.CocyclePairRankOneComposition.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.

(** * Explicit Rank-One Conjugacy Normal Forms

    Use the selected left change and, when needed, a shear fixing its image.
    The inverse is the same adjugate throughout. This is a finite model
    calculation, not a chosen image or a global action. *)

(** * 显式秩一共轭标准形

    使用所选左变换，并在需要时使用固定其像的剪切。
    始终使用同一个伴随逆。这是有限模型计算，而非选定像或全局作用。 *)

(** Correct the remaining row after sending the image to the first coordinate. *)

(** 将像送到第一坐标后，修正剩余行。 *)

Definition BoolPairRankOneConjugator (c : BoolPairEndCode) : BoolPairEndCode
  := let l := BoolPairEndLeft c in
     let m := BoolPairEndComp l (BoolPairEndComp c (BoolPairEndAdj l)) in
     BoolPairEndComp
       (if andb (BoolPairRankOneInteraction c c) (fst (snd m))
        then ((true,false),(true,true)) else BoolPairEndId) l.

(** Every computed coordinate change is invertible. *)

(** 每个计算出的坐标变换均可逆。 *)

Lemma bool_pair_rank_one_conjugator_positive (c : BoolPairEndCode)
  : BoolPairEndDet (BoolPairRankOneConjugator c) = true.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** The scalar distinguishes the projection and nilpotent conjugacy representatives. *)

(** 此标量区分投影和幂零共轭代表。 *)

Lemma bool_pair_rank_one_conjugacy_normal (c : BoolPairEndCode)
  (H : BoolPairEndRank c = PairRankOne)
  : BoolPairEndComp (BoolPairEndComp (BoolPairRankOneConjugator c) c)
      (BoolPairEndAdj (BoolPairRankOneConjugator c)) =
    if BoolPairRankOneInteraction c c then BoolPairEndProjection else BoolPairNilpotentCode.
Proof.
  destruct c as [[a b][d e]]. destruct a,b,d,e; cbn in H; try discriminate H; reflexivity.
Qed.

(** ** The Original Actual Map and its Specified Coordinate Isomorphism

    Reuse the general endomorphism conjugation and coefficient inverse witness. *)

(** ** 原实际映射及其指定坐标同构

    复用一般自态射共轭及系数逆见证。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Let q := BoolPairRankOneConjugator (BoolPairEndEncode a).

(** Store the computed forward and the same decoded adjugate inverse. *)

(** 存储计算出的正向及同一解码伴随逆。 *)

Definition BoolPairRankOneConjugatingIso : @iso C BoolPairCocycleModel BoolPairCocycleModel.
Proof.
  exists (BoolPairEndDecode q).
  exact (cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF q)
    (BoolPairEndCoefficientF (BoolPairEndAdj q))
    (bool_pair_end_adj_l q (bool_pair_rank_one_conjugator_positive _))
    (bool_pair_end_adj_r q (bool_pair_rank_one_conjugator_positive _))).
Defined.

(** The stored reverse is the original decoded adjugate, by computation. *)

(** 所存反向按计算恰为原解码伴随。 *)

Lemma bool_pair_rank_one_conjugating_inverse
  : BoolPairRankOneConjugatingIso.2.1 = BoolPairEndDecode (BoolPairEndAdj q).
Proof. reflexivity. Qed.

(** General conjugation sends the supplied map to its actual finite normal form. *)

(** 一般共轭将给定映射送到其实际有限标准形。 *)

Lemma bool_pair_rank_one_actual_conjugacy
  (H : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  : @fmap _ _ (EndMonoidConjugationF BoolPairRankOneConjugatingIso) tt tt a ≈N
    BoolPairEndDecode
      (if BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a)
       then BoolPairEndProjection else BoolPairNilpotentCode).
Proof.
  rewrite (@end_monoid_conjugation_map C _ _ BoolPairRankOneConjugatingIso a).
  change (((BoolPairEndDecode q ∘Nv a) ∘Nv BoolPairEndDecode (BoolPairEndAdj q)) ≈N
    BoolPairEndDecode (if BoolPairRankOneInteraction (BoolPairEndEncode a) (BoolPairEndEncode a)
      then BoolPairEndProjection else BoolPairNilpotentCode)).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_end_encode_comp, !bool_pair_end_encode_decode.
  exact (bool_pair_rank_one_conjugacy_normal _ H).
Qed.

End Actual.
