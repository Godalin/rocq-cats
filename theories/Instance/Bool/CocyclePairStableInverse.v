From Cats Require Export Instance.Bool.CocyclePairDynamics.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural.

(** * The Original Fifth Iterate as a Stable-Part Inverse

    Keep the original actual map and its fifth iterate. Their products are
    the accepted sixth-iterate projector, not generally the identity.
    No general inverse structure or chosen image is installed. *)

(** * 原第五次迭代作为稳定部分逆

    保留原实际映射及其第五次迭代。两者乘积是已接收的第六次迭代投影，
    一般并非恒等。不安装一般逆结构或选定像。 *)

(** Retain the fifth original iterate as computational inverse data. *)

(** 保留原第五次迭代作为可计算逆数据。 *)

Definition BoolPairStableInverseN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := BoolPairIterateN a 5.

(** Respectfulness follows from the accepted iteration law. *)

(** 保相等性由已接收迭代律导出。 *)

Global Instance bool_pair_stable_inverse_proper : Proper (NatEq ==> NatEq) BoolPairStableInverseN.
Proof. intros a b E. exact (bool_pair_iterate_proper a b E 5 5 eq_refl). Qed.

(** The inverse after the original map is the original stable projector. *)

(** 逆复合原映射是原稳定投影。 *)

Lemma bool_pair_stable_inverse_l a
  : (BoolPairStableInverseN a ∘Nv a) ≈N BoolPairStableProjectorN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableInverseN, BoolPairStableProjectorN.
  rewrite bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The opposite product is the same selected projector. *)

(** 相反顺序的乘积是同一所选投影。 *)

Lemma bool_pair_stable_inverse_r a
  : (a ∘Nv BoolPairStableInverseN a) ≈N BoolPairStableProjectorN a.
Proof.
  transitivity (BoolPairStableInverseN a ∘Nv a); [|apply bool_pair_stable_inverse_l].
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableInverseN.
  rewrite !bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The inverse lives in the stable part: the inverse sandwich returns the same inverse. *)

(** 逆位于稳定部分：逆的夹心复合仍返回同一逆。 *)

Lemma bool_pair_stable_inverse_sandwich a
  : ((BoolPairStableInverseN a ∘Nv a) ∘Nv BoolPairStableInverseN a) ≈N BoolPairStableInverseN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableInverseN.
  rewrite !bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** After the transient part, the inverse cancels an additional step. *)

(** 暂态部分消失后，此逆消去额外一步。 *)

Lemma bool_pair_stable_inverse_cancel a
  : (BoolPairIterateN a 3 ∘Nv BoolPairStableInverseN a) ≈N BoolPairIterateN a 2.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableInverseN.
  rewrite bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** For an invertible actual map the stable projector is identity. *)

(** 对可逆实际映射，稳定投影为恒等。 *)

Lemma bool_pair_stable_projector_full a (H : BoolPairEndDet (BoolPairEndEncode a) = true)
  : BoolPairStableProjectorN a ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableProjectorN.
  rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; cbn in H; try discriminate H; reflexivity.
Qed.

(** ** Given Actual Inverses

    Reuse the existing inverse interface and uniqueness; never identify inverse records. *)

(** ** 给定实际逆

    复用已有逆接口及唯一性；不等同逆记录。 *)

Section Invertible.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndDet (BoolPairEndEncode a) = true).

(** Keep the same fifth iterate when it is an inverse on the whole model. *)

(** 当第五次迭代为整个模型上的逆时，仍保留同一迭代。 *)

Definition bool_pair_stable_inverse_is_iso : @is_iso C _ _ a.
Proof.
  exists (BoolPairStableInverseN a). split.
  - change ((BoolPairStableInverseN a ∘Nv a) ≈N IdN).
    rewrite bool_pair_stable_inverse_l. exact (bool_pair_stable_projector_full a H).
  - change ((a ∘Nv BoolPairStableInverseN a) ≈N IdN).
    rewrite bool_pair_stable_inverse_r. exact (bool_pair_stable_projector_full a H).
Defined.

(** Any independently supplied inverse agrees by NatEq, not equality of records. *)

(** 任意独立给定逆按 NatEq 一致，而非记录相等。 *)

Lemma bool_pair_stable_inverse_selected (K : @is_iso C _ _ a)
  : BoolPairStableInverseN a ≈N K.1.
Proof.
  exact (@inverse_unique C _ _ a (BoolPairStableInverseN a) K.1
    (fst bool_pair_stable_inverse_is_iso.2) (snd K.2)).
Qed.

End Invertible.
