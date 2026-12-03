From Cats Require Export Instance.Bool.CocyclePairImageContainment.
From Cats Require Import Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.

(** * The Three Rank-One Image Directions

    Read a nonzero column in the native Boolean-pair code. The rank-one
    premise makes this the direction of the original image inclusion.
    No image object or code bundle is chosen. *)

(** * 三个秩一像方向

    读取原生 Boolean 对编码的一个非零列。秩一前提使其成为原像包含的方向。
    不选择像对象或编码 bundle。 *)

(** Read the first nonzero column, using the second when the first is zero. *)

(** 读取第一个非零列；第一列为零时使用第二列。 *)

Definition BoolPairImageDirection (c : BoolPairEndCode) : BoolPairMonoid
  := match fst c with (false,false) => snd c | v => v end.

(** Rank one leaves exactly the two coordinate directions and the diagonal. *)

(** 秩一恰留下两个坐标方向及对角方向。 *)

Lemma bool_pair_image_direction_cases (c : BoolPairEndCode)
  (H : BoolPairEndRank c = PairRankOne)
  : BoolPairImageDirection c = (true,false) ∨
    BoolPairImageDirection c = (false,true) ∨
    BoolPairImageDirection c = (true,true).
Proof.
  destruct c as [[a b][d e]]. destruct a,b,d,e; cbn in H; try discriminate H;
    cbn; auto.
Qed.

(** The original inclusion sends the single Boolean generator to this native direction. *)

(** 原包含将单 Boolean 生成元送到此原生方向。 *)

Lemma bool_pair_image_inclusion_direction (c : BoolPairEndCode)
  (H : BoolPairEndRank c = PairRankOne)
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (BoolPairRankOneInclusionN c 2 (two_cocycle_triangle_resp (M := BoolS_Monoid) true))
    = BoolPairImageDirection c.
Proof.
  destruct c as [[a b][d e]]. destruct a,b,d,e; cbn in H; try discriminate H; reflexivity.
Qed.

(** Equal directions give specified-equal original inclusions, not equal records. *)

(** 方向相等给出原包含的指定相等，而非记录相等。 *)

Lemma bool_pair_image_direction_inclusion (c d : BoolPairEndCode)
  (Hc : BoolPairEndRank c = PairRankOne) (Hd : BoolPairEndRank d = PairRankOne)
  (E : BoolPairImageDirection c = BoolPairImageDirection d)
  : BoolPairRankOneInclusionN c ≈N BoolPairRankOneInclusionN d.
Proof.
  apply (snd (cocycle_coefficient_eq_iff _ _)). intro x.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hd,E; try discriminate Hc;
    try discriminate Hd; try discriminate E; destruct x; split; reflexivity.
Qed.

(** ** Containment of Two Given Rank-One Maps

    The accepted containment criterion reduces to one of the three native directions. *)

(** ** 两个给定秩一映射的像包含

    已接收包含判据化为三个原生方向之一。 *)

Section Containment.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Ha : BoolPairEndRank (BoolPairEndEncode a) = PairRankOne)
  (Hb : BoolPairEndRank (BoolPairEndEncode b) = PairRankOne).

(** Fixing the original inclusion is equivalent to equality of native directions. *)

(** 固定原包含等价于原生方向相等。 *)

Lemma bool_pair_image_direction_fixed_iff
  : ((BoolPairImageProjector b ∘Nv BoolPairRankOneInclusionN (BoolPairEndEncode a)) ≈N
      BoolPairRankOneInclusionN (BoolPairEndEncode a)) ↔
    BoolPairImageDirection (BoolPairEndEncode a) = BoolPairImageDirection (BoolPairEndEncode b).
Proof.
  split; intro E.
  - pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid)) _ _
      (E 2 (two_cocycle_triangle_resp (M := BoolS_Monoid) true))) as Q.
    destruct Q as [Q R].
    remember (BoolPairEndEncode a) as c in *.
    remember (BoolPairEndEncode b) as d in *.
    destruct c as [[r s][t u]], d as [[v w][x y]].
    destruct r,s,t,u,v,w,x,y; cbn in Ha,Hb; try discriminate Ha; try discriminate Hb;
      cbn in Q,R; try discriminate Q; try discriminate R; reflexivity.
  - pose proof (bool_pair_image_direction_inclusion _ _ Ha Hb E) as I.
    rewrite I. exact (bool_pair_image_projector_inclusion b).
Qed.

(** Containment of original maps is exactly equality of their rank-one image directions. *)

(** 原映射的像包含恰为其秩一像方向相等。 *)

Lemma bool_pair_image_direction_containment_iff
  : ((BoolPairImageProjector b ∘Nv a) ≈N a) ↔
    BoolPairImageDirection (BoolPairEndEncode a) = BoolPairImageDirection (BoolPairEndEncode b).
Proof.
  rewrite (bool_pair_rank_one_image_containment a Ha b).
  exact bool_pair_image_direction_fixed_iff.
Qed.

End Containment.
