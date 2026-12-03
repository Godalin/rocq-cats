From Cats Require Export Instance.Bool.CocyclePairImageComparison.
From Cats Require Import Instance.Bool.CocycleModel Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.

(** * Testing Image Containment on the Original Maps

    Use the original rank-one projection/section to recover the inclusion
    from the supplied map. No chosen images or equality of records is needed. *)

(** * 在原映射上检验像包含

    使用原秩一投影/截面，从给定映射恢复包含。
    无需选定像或记录相等。 *)

(** ** A Supplied Rank-One Actual Map

    Keep its original section; only the specified factor equation is transported. *)

(** ** 给定秩一实际映射

    保留其原截面，仅运输指定分解方程。 *)

Section Containment.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne).
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Let i := BoolPairRankOneInclusionN (BoolPairEndEncode a).
Let p := BoolPairRankOneProjectionN (BoolPairEndEncode a).
Let t := BoolPairRankOneSectionN (BoolPairEndEncode a).
Let factor : @HomEq C _ _ (@comp C _ _ _ i p) a
  := bool_pair_rank_one_actual_factor a H.
Let split_law : @HomEq C _ _ (@comp C _ _ _ p t) (@id C BoolCocycleModel)
  := bool_pair_rank_one_projection_split (BoolPairEndEncode a).

(** The original map after its original section recovers the original inclusion. *)

(** 原映射复合其原截面，恢复原包含。 *)

Lemma bool_pair_rank_one_image_section : (a ∘Nv t) ≈N i.
Proof.
  change (@HomEq C _ _ (@comp C _ _ _ a t) i).
  rewrite <- factor, (@comp_assoc C), split_law, (@comp_id_r C). reflexivity.
Qed.

(** Testing the projector on the map is equivalent to testing it on the inclusion. *)

(** 在映射上检验投影等价于在包含上检验。 *)

Lemma bool_pair_rank_one_image_containment (b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : ((BoolPairImageProjector b ∘Nv a) ≈N a) ↔
    ((BoolPairImageProjector b ∘Nv i) ≈N i).
Proof.
  pose proof bool_pair_rank_one_image_section as S.
  change (@HomEq C _ _ (@comp C _ _ _ a t) i) in S.
  change ((@HomEq C _ _ (@comp C _ _ _ (BoolPairImageProjector b) a) a) ↔
    (@HomEq C _ _ (@comp C _ _ _ (BoolPairImageProjector b) i) i)).
  split; intro K.
  - rewrite <- S, <- (@comp_assoc C), K. reflexivity.
  - rewrite <- factor, <- (@comp_assoc C), K. reflexivity.
Qed.

End Containment.

(** ** Mutual Tests on the Original Maps

    Reuse the accepted comparison with exactly its original forward and reverse factors. *)

(** ** 原映射上的相互检验

    复用已接收比较，完整保留其原正反因子。 *)

Section Mutual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  (Hb : BoolPairEndRank (BoolPairEndEncode b) = PairRankOne)
  (H : (BoolPairImageProjector b ∘Nv a) ≈N a)
  (K : (BoolPairImageProjector a ∘Nv b) ≈N b).

(** Retain the original comparison inverse while accepting tests on actual maps. *)

(** 接受实际映射上的检验，同时保留原比较逆。 *)

Definition bool_pair_rank_one_image_compare_iso
  : @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ (BoolPairImageCompare a b)
  := bool_pair_image_compare_iso a b
      (fst (bool_pair_rank_one_image_containment a Ha b) H)
      (fst (bool_pair_rank_one_image_containment b Hb a) K).

End Mutual.
