From Cats Require Export Instance.Bool.CocyclePairRankOneImage.
From Cats Require Import Instance.Bool.CocycleModel Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.

(** * A Retract onto the Actual Rank-One Image

    Use the original inclusion's retraction, not the original map's projection.
    These choices need not coincide. No chosen image is installed. *)

(** * 到实际秩一像的收缩

    使用原包含的收缩，而非原映射的投影；这两个选择未必一致。
    不安装选定像。 *)

(** ** The Given Image Inclusion

    The separately split inclusion already determines a projector,
    independently of whether the supplied map is idempotent. *)

(** ** 给定像包含

    独立分裂的包含已经确定投影，无需给定映射自身幂等。 *)

Section Retract.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let c := BoolPairEndEncode a.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Let split_law : @HomEq C _ _
  (@comp C _ _ _ (BoolPairRankOneRetractionN c) (BoolPairRankOneInclusionN c))
  (@id C BoolCocycleModel) := bool_pair_rank_one_inclusion_split c.

(** Retain the original inclusion and its own selected retraction. *)

(** 保留原包含及其自身选定的收缩。 *)

Definition BoolPairImageProjector : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := BoolPairRankOneInclusionN c ∘Nv BoolPairRankOneRetractionN c.

(** The projector fixes the original image inclusion. *)

(** 投影固定原像包含。 *)

Lemma bool_pair_image_projector_inclusion
  : (BoolPairImageProjector ∘Nv BoolPairRankOneInclusionN c) ≈N BoolPairRankOneInclusionN c.
Proof.
  change (@HomEq C _ _ (@comp C _ _ _ (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c)) (BoolPairRankOneInclusionN c)) (BoolPairRankOneInclusionN c)).
  rewrite (@comp_assoc C), split_law, (@comp_id_r C). reflexivity.
Qed.

(** Its original retraction is unchanged after projection. *)

(** 原收缩在投影后保持不变。 *)

Lemma bool_pair_image_projector_retraction
  : (BoolPairRankOneRetractionN c ∘Nv BoolPairImageProjector) ≈N BoolPairRankOneRetractionN c.
Proof.
  change (@HomEq C _ _ (@comp C _ _ _ (BoolPairRankOneRetractionN c) (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c))) (BoolPairRankOneRetractionN c)).
  rewrite <- (@comp_assoc C), split_law, (@comp_id_l C). reflexivity.
Qed.

(** The selected projector is idempotent in NatEq. *)

(** 所选投影按 NatEq 幂等。 *)

Lemma bool_pair_image_projector_idempotent
  : (BoolPairImageProjector ∘Nv BoolPairImageProjector) ≈N BoolPairImageProjector.
Proof.
  change (@HomEq C _ _
    (@comp C _ _ _ (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c))
      (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c)))
    (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c))).
  rewrite (@comp_assoc C), <- (@comp_assoc C _ _ _ _ (BoolPairRankOneRetractionN c)), split_law, (@comp_id_l C).
  reflexivity.
Qed.

(** Every supplied rank-one map lands in this retract. *)

(** 每个给定秩一映射都落在此收缩中。 *)

Lemma bool_pair_image_projector_map
  (H : BoolPairEndRank c = PairRankOne)
  : (BoolPairImageProjector ∘Nv a) ≈N a.
Proof.
  pose proof (bool_pair_rank_one_actual_factor a H) as E.
  change (@HomEq C _ _ (@comp C _ _ _ (BoolPairRankOneInclusionN c)
    (BoolPairRankOneProjectionN c)) a) in E.
  change (@HomEq C _ _ (@comp C _ _ _
    (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c)) a) a).
  rewrite <- E, (@comp_assoc C), <- (@comp_assoc C _ _ _ _ (BoolPairRankOneRetractionN c)),
    split_law, (@comp_id_l C). reflexivity.
Qed.

(** ** Fixed Arrows from Any Simplicial Source

    Their factors are computed using the same original retraction.
    Uniqueness uses the original split law, not a new image UP. *)

(** ** 来自任意单纯源的固定箭头

    分解因子用同一原收缩计算。唯一性使用原分裂律，
    而非新的像泛性质。 *)

Section Fixed.
Context (X : Fct (Δ^op) SetCat@{Set Set _ _}) (x : X ⇒ BoolPairCocycleModel).

(** The factor retains the supplied arrow before the original retraction. *)

(** 因子保留给定箭头，并在其后复合原收缩。 *)

Definition BoolPairImageRetractFactor : X ⇒ BoolCocycleModel
  := BoolPairRankOneRetractionN c ∘Nv x.

(** A fixed arrow factors through the original inclusion, and conversely. *)

(** 箭头被固定当且仅当它通过原包含分解。 *)

Lemma bool_pair_image_fixed_iff
  : ((BoolPairImageProjector ∘Nv x) ≈N x) ↔
    ((BoolPairRankOneInclusionN c ∘Nv BoolPairImageRetractFactor) ≈N x).
Proof.
  change ((@HomEq C _ _ (@comp C _ _ _
    (@comp C _ _ _ (BoolPairRankOneInclusionN c) (BoolPairRankOneRetractionN c)) x) x) ↔
    (@HomEq C _ _ (@comp C _ _ _ (BoolPairRankOneInclusionN c)
      (@comp C _ _ _ (BoolPairRankOneRetractionN c) x)) x)).
  rewrite (@comp_assoc C). reflexivity.
Qed.

(** Any factor with the required boundary is specified-equal to the retained factor. *)

(** 任何满足所需边界的因子均与保留因子按指定相等一致。 *)

Lemma bool_pair_image_retract_factor_unique (q : X ⇒ BoolCocycleModel)
  (Q : (BoolPairRankOneInclusionN c ∘Nv q) ≈N x)
  : q ≈N BoolPairImageRetractFactor.
Proof.
  change (@HomEq C _ _ (@comp C _ _ _ (BoolPairRankOneInclusionN c) q) x) in Q.
  change (@HomEq C _ _ q (@comp C _ _ _ (BoolPairRankOneRetractionN c) x)).
  rewrite <- Q, <- (@comp_assoc C), split_law, (@comp_id_l C). reflexivity.
Qed.

End Fixed.
End Retract.
