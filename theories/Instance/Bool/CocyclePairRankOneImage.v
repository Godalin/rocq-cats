From Cats Require Export Instance.Bool.CocyclePairRankOne Cat.SplitImage.
From Cats Require Import Instance.Bool.CocycleModel Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.

(** * The Actual Rank-One Image Candidate

    Reuse the original models, projection/section and inclusion/retraction.
    The accepted split-factor image supplies the universal property; no
    chosen image instance or new model is introduced. *)

(** * 实际秩一像候选

    复用原模型、投影/截面及包含/收缩。已接收的分裂分解像提供泛性质；
    不引入选定像实例或新模型。 *)

(** ** A Given Rank-One Actual Map

    All comparisons take place in the original functor category and NatEq. *)

(** ** 给定秩一实际映射

    全部比较位于原函子范畴中，使用 NatEq。 *)

Section Image.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne).
Let c := BoolPairEndEncode a.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.

(** The original retraction proves the original inclusion monic. *)

(** 原收缩证明原包含为单态射。 *)

Definition BoolPairRankOneImageMono : @Mono C BoolCocycleModel BoolPairCocycleModel.
Proof.
  unshelve refine ({|mor := _; mor_mono := _|} : @Mono C BoolCocycleModel BoolPairCocycleModel).
  - exact (BoolPairRankOneInclusionN c).
  - exact (@mono_of_left_inverse C _ _ _ _ (bool_pair_rank_one_inclusion_split c)).
Defined.

(** Instantiate the accepted image construction with the original projection and section. *)

(** 用原投影和截面实例化已接收的像构造。 *)

Definition bool_pair_rank_one_image : @is_image C _ _ _ a BoolPairRankOneImageMono
  := @split_factor_image C _ _ _ a
      (BoolPairRankOneProjectionN c) (BoolPairRankOneSectionN c)
      (bool_pair_rank_one_projection_split c) BoolPairRankOneImageMono
      (bool_pair_rank_one_actual_factor a H).

(** The source witness remains the exact original projection. *)

(** 源见证仍为原投影本身。 *)

Lemma bool_pair_rank_one_image_source
  : (fst bool_pair_rank_one_image).1 = BoolPairRankOneProjectionN c.
Proof. reflexivity. Qed.

(** ** A Supplied Containing Subobject

    Retain its original factor and equation, without comparing witness records. *)

(** ** 给定的包含子对象

    保留其原分解因子及方程，不比较见证记录。 *)

Section Factor.
Context (s : @Sub C BoolPairCocycleModel) (h : @Hom C BoolPairCocycleModel s)
  (K : @HomEq C _ _ a (@comp C _ _ _ (sub_mono _ s) h)).

(** Read the original mediator from image minimality. *)

(** 从像最小性读取原中介。 *)

Definition BoolPairRankOneImageFactor : @Hom C BoolCocycleModel s
  := (snd bool_pair_rank_one_image s (h;K)).1.

(** The native mediator is exactly the supplied factor after the original section. *)

(** 原生中介恰为给定因子复合原截面。 *)

Lemma bool_pair_rank_one_image_factor_map
  : BoolPairRankOneImageFactor = @comp C _ _ _ h (BoolPairRankOneSectionN c).
Proof. reflexivity. Qed.

(** The target boundary is the image's existing minimality equation. *)

(** 目标边界是像已有的最小性方程。 *)

Lemma bool_pair_rank_one_image_factor_target
  : @HomEq C _ _ (@comp C _ _ _ (sub_mono _ s) BoolPairRankOneImageFactor)
      (BoolPairRankOneInclusionN c).
Proof. symmetry. exact (snd bool_pair_rank_one_image s (h;K)).2. Qed.

(** Monic cancellation recovers the original source factor as well. *)

(** 单态消去也恢复原源因子。 *)

Lemma bool_pair_rank_one_image_factor_source
  : @HomEq C _ _ (@comp C _ _ _ BoolPairRankOneImageFactor (BoolPairRankOneProjectionN c)) h.
Proof.
  apply (@mor_mono C _ _ (sub_mono _ s)).
  rewrite <- comp_assoc, bool_pair_rank_one_image_factor_target.
  transitivity a; [apply bool_pair_rank_one_actual_factor; exact H | exact K].
Qed.

(** Any target-compatible mediator is specified-equal to this retained mediator. *)

(** 任何满足目标边界的中介都与此保留中介按指定相等一致。 *)

Lemma bool_pair_rank_one_image_factor_unique (q : @Hom C BoolCocycleModel s)
  (Q : @HomEq C _ _ (@comp C _ _ _ (sub_mono _ s) q) (BoolPairRankOneInclusionN c))
  : @HomEq C _ _ q BoolPairRankOneImageFactor.
Proof.
  apply (@mor_mono C _ _ (sub_mono _ s)).
  transitivity (BoolPairRankOneInclusionN c); [exact Q | symmetry].
  exact bool_pair_rank_one_image_factor_target.
Qed.

End Factor.
End Image.
