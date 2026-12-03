From Cats Require Export Instance.Bool.CocyclePairImageRetract.
From Cats Require Import Instance.Bool.CocycleModel Cat.Core Cat.Morphism Cat.Functor.Core Cat.Natural.

(** * Comparing the Original Image Inclusions

    Retain each inclusion and its own retraction. Mutual fixed-image
    equations give explicit inverse factors, not equality of records. *)

(** * 比较原像包含

    保留每个包含及其自身收缩。相互固定像的方程给出显式互逆因子，
    而非记录相等。 *)

(** ** Two Supplied Actual Maps

    These operations use their separately split image inclusions.
    Rank witnesses are only needed when interpreting them as images of maps. *)

(** ** 两个给定实际映射

    这些操作使用各自独立分裂的像包含；仅在将其解释为映射的像时需要秩见证。 *)

Section Comparison.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Let ia := BoolPairRankOneInclusionN (BoolPairEndEncode a).
Let ib := BoolPairRankOneInclusionN (BoolPairEndEncode b).

(** Map the first original image domain into the second using its retraction. *)

(** 使用第二个收缩，将第一个原像定义域映入第二个。 *)

Definition BoolPairImageCompare : BoolCocycleModel ⇒ BoolCocycleModel
  := BoolPairImageRetractFactor b BoolCocycleModel ia.

(** A fixed-image equation is exactly the required inclusion boundary. *)

(** 固定像方程恰给出所需包含边界。 *)

Lemma bool_pair_image_compare_target
  (H : (BoolPairImageProjector b ∘Nv ia) ≈N ia)
  : (ib ∘Nv BoolPairImageCompare) ≈N ia.
Proof. exact (fst (bool_pair_image_fixed_iff b BoolCocycleModel ia) H). Qed.

(** ** Mutual Image Containment

    Keep both supplied fixed-image equations. The accepted factor uniqueness
    supplies each inverse equation, so no image UP is reproved. *)

(** ** 像的相互包含

    保留两个给定固定像方程。已接收的因子唯一性提供两个逆方程，
    不重证像泛性质。 *)

Section Mutual.
Context (H : (BoolPairImageProjector b ∘Nv ia) ≈N ia)
  (K : (BoolPairImageProjector a ∘Nv ib) ≈N ib).
Let back := BoolPairImageRetractFactor a BoolCocycleModel ib.

(** The reverse factor after the forward one is specified-equal to identity. *)

(** 反向因子复合正向因子按指定相等为恒等。 *)

Lemma bool_pair_image_compare_inv_l
  : (back ∘Nv BoolPairImageCompare) ≈N (IdN : BoolCocycleModel ⇒ BoolCocycleModel).
Proof.
  transitivity (BoolPairImageRetractFactor a BoolCocycleModel ia).
  - apply bool_pair_image_retract_factor_unique.
    pose proof (fst (bool_pair_image_fixed_iff a BoolCocycleModel ib) K) as B.
    pose proof (bool_pair_image_compare_target H) as F.
    change (@HomEq C _ _ (@comp C _ _ _ ia back) ib) in B.
    change (@HomEq C _ _ (@comp C _ _ _ ib BoolPairImageCompare) ia) in F.
    change (@HomEq C _ _ (@comp C _ _ _ ia (@comp C _ _ _ back BoolPairImageCompare)) ia).
    rewrite <- (@comp_assoc C), B. exact F.
  - exact (bool_pair_rank_one_inclusion_split (BoolPairEndEncode a)).
Qed.

(** The forward factor after the reverse one is likewise identity. *)

(** 正向因子复合反向因子同样为恒等。 *)

Lemma bool_pair_image_compare_inv_r
  : (BoolPairImageCompare ∘Nv back) ≈N (IdN : BoolCocycleModel ⇒ BoolCocycleModel).
Proof.
  transitivity (BoolPairImageRetractFactor b BoolCocycleModel ib).
  - apply bool_pair_image_retract_factor_unique.
    pose proof (fst (bool_pair_image_fixed_iff a BoolCocycleModel ib) K) as B.
    pose proof (bool_pair_image_compare_target H) as F.
    change (@HomEq C _ _ (@comp C _ _ _ ia back) ib) in B.
    change (@HomEq C _ _ (@comp C _ _ _ ib BoolPairImageCompare) ia) in F.
    change (@HomEq C _ _ (@comp C _ _ _ ib (@comp C _ _ _ BoolPairImageCompare back)) ib).
    rewrite <- (@comp_assoc C), F. exact B.
  - exact (bool_pair_rank_one_inclusion_split (BoolPairEndEncode b)).
Qed.

(** Store the computed reverse factor in the existing functor-category inverse witness. *)

(** 在已有函子范畴逆见证中存储计算出的反向因子。 *)

Definition bool_pair_image_compare_iso : @is_iso C _ _ BoolPairImageCompare.
Proof.
  exists back. split; [exact bool_pair_image_compare_inv_l | exact bool_pair_image_compare_inv_r].
Defined.

End Mutual.
End Comparison.
