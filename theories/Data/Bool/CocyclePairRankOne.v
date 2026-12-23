From Cats Require Export
  Data.Bool.CocyclePairNormalForm
  Algebra.Monoid.Square.
From Cats.Set.Simplicial Require Export Cocycle.Split.
From Cats Require Import Data.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.

(** * Rank-One Factorization through the Single Boolean Model

    The inclusion and projection split separately. Their chosen partners
    need not be each other: a rank-one map may be nilpotent. *)

(** * 经单 Boolean 模型的秩一分解

    包含与投影分别分裂，其选定搭档未必互为彼此；秩一映射可以幂零。 *)

(** Undo the selected left change after the original first-coordinate inclusion. *)

(** 在原第一坐标包含后撤销所选左变换。 *)

Definition BoolPairRankOneInclusionF (c : BoolPairEndCode)
  := BoolPairEndCoefficientF (BoolPairEndAdj (BoolPairEndLeft c)) ∘F MonoidSquareInlF BoolS_Monoid.

(** Undo the selected right change before projection. *)

(** 在投影前撤销所选右变换。 *)

Definition BoolPairRankOneProjectionF (c : BoolPairEndCode)
  := MonoidSquareFstF BoolS_Monoid ∘F BoolPairEndCoefficientF (BoolPairEndAdj (BoolPairEndRight c)).

(** The inclusion's retraction uses the forward left change. *)

(** 包含的收缩使用正向左变换。 *)

Definition BoolPairRankOneRetractionF (c : BoolPairEndCode)
  := MonoidSquareFstF BoolS_Monoid ∘F BoolPairEndCoefficientF (BoolPairEndLeft c).

(** The projection's section uses the forward right change. *)

(** 投影的截面使用正向右变换。 *)

Definition BoolPairRankOneSectionF (c : BoolPairEndCode)
  := BoolPairEndCoefficientF (BoolPairEndRight c) ∘F MonoidSquareInlF BoolS_Monoid.

(** The actual inclusion starts at the existing single Boolean cocycle model. *)

(** 实际包含从已有单 Boolean cocycle 模型出发。 *)

Definition BoolPairRankOneInclusionN (c : BoolPairEndCode) : BoolCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN (BoolPairRankOneInclusionF c).

(** The actual projection ends at that same original model. *)

(** 实际投影落在同一原模型中。 *)

Definition BoolPairRankOneProjectionN (c : BoolPairEndCode) : BoolPairCocycleModel ⇒ BoolCocycleModel
  := CocycleCoefficientN (BoolPairRankOneProjectionF c).

(** Retain the inclusion's separately selected retraction. *)

(** 保留包含的独立选定收缩。 *)

Definition BoolPairRankOneRetractionN (c : BoolPairEndCode) : BoolPairCocycleModel ⇒ BoolCocycleModel
  := CocycleCoefficientN (BoolPairRankOneRetractionF c).

(** Retain the projection's separately selected section. *)

(** 保留投影的独立选定截面。 *)

Definition BoolPairRankOneSectionN (c : BoolPairEndCode) : BoolCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN (BoolPairRankOneSectionF c).

(** The given inverse of the left change proves the actual inclusion split. *)

(** 左变换的给定逆证明实际包含分裂。 *)

Lemma bool_pair_rank_one_inclusion_split (c : BoolPairEndCode)
  : (BoolPairRankOneRetractionN c ∘Nv BoolPairRankOneInclusionN c) ≈N IdN.
Proof.
  apply cocycle_coefficient_retraction. intro x.
  exact (fst (bool_pair_end_adj_r (BoolPairEndLeft c) (bool_pair_end_left_positive c) (x,false))).
Qed.

(** The same selected inverse of the right change proves the projection split. *)

(** 右变换的同一所选逆证明投影分裂。 *)

Lemma bool_pair_rank_one_projection_split (c : BoolPairEndCode)
  : (BoolPairRankOneProjectionN c ∘Nv BoolPairRankOneSectionN c) ≈N IdN.
Proof.
  apply cocycle_coefficient_retraction. intro x.
  exact (fst (bool_pair_end_adj_l (BoolPairEndRight c) (bool_pair_end_right_positive c) (x,false))).
Qed.

(** Rank one identifies the decoded map with these actual two factors. *)

(** 秩一将解码映射与这两个实际因子联系起来。 *)

Lemma bool_pair_rank_one_factor (c : BoolPairEndCode) (H : BoolPairEndRank c = PairRankOne)
  : (BoolPairRankOneInclusionN c ∘Nv BoolPairRankOneProjectionN c) ≈N BoolPairEndDecode c.
Proof.
  transitivity (CocycleCoefficientN (BoolPairRankOneInclusionF c ∘F BoolPairRankOneProjectionF c)).
  - symmetry. apply cocycle_coefficient_comp.
  - apply (snd (cocycle_coefficient_eq_iff _ _)). apply bool_pair_coefficient_basis;
      destruct c as [[a b][d e]]; destruct a,b,d,e; cbn in H; try discriminate H; split; reflexivity.
Qed.

(** The comparison retains the original supplied actual map, not equality of representatives. *)

(** 比较保留给定的原实际映射，而非代表相等。 *)

Lemma bool_pair_rank_one_actual_factor (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  : (BoolPairRankOneInclusionN (BoolPairEndEncode a) ∘Nv
      BoolPairRankOneProjectionN (BoolPairEndEncode a)) ≈N a.
Proof.
  transitivity (BoolPairEndDecode (BoolPairEndEncode a)).
  - exact (bool_pair_rank_one_factor _ H).
  - apply bool_pair_end_decode_encode.
Qed.

(** This rank-one map sends the second coordinate into the first and kills the first. *)

(** 此秩一映射将第二坐标送入第一坐标，并消去第一坐标。 *)

Definition BoolPairNilpotentCode : BoolPairEndCode := ((false,false),(true,false)).

(** Its square is the actual zero map. *)

(** 其平方为实际零映射。 *)

Lemma bool_pair_nilpotent_square
  : (BoolPairEndDecode BoolPairNilpotentCode ∘Nv BoolPairEndDecode BoolPairNilpotentCode) ≈N
      BoolPairEndDecode BoolPairEndZero.
Proof.
  transitivity (BoolPairEndDecode (BoolPairEndComp BoolPairNilpotentCode BoolPairNilpotentCode)).
  - symmetry. apply bool_pair_end_decode_comp.
  - reflexivity.
Qed.

(** The separately split factors are not mutual inverses. *)

(** 分别分裂的两个因子并非互逆。 *)

Lemma bool_pair_nilpotent_factors_not_mutual
  : ¬ ((BoolPairRankOneProjectionN BoolPairNilpotentCode ∘Nv
      BoolPairRankOneInclusionN BoolPairNilpotentCode) ≈N (IdN : BoolCocycleModel ⇒ BoolCocycleModel)).
Proof.
  intro E. pose proof (func_proper (two_cocycle_triangle_value_resp (M := BoolS_Monoid)) _ _
    (E 2 (two_cocycle_triangle_resp (M := BoolS_Monoid) true))) as K.
  discriminate K.
Qed.
