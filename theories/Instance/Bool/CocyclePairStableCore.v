From Cats Require Export Instance.Bool.CocyclePairStableInverse.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Removing the Transient Part of a Boolean-Pair Map

    Retain the original seventh iterate. Idempotence below concerns this
    normalization operation, not idempotence of its output self-map.
    No image object or general inverse structure is chosen. *)

(** * 去除 Boolean 对映射的暂态部分

    保留原第七次迭代。后续幂等性针对规范化运算，并非其输出自映射幂等。
    不选择像对象或一般逆结构。 *)

(** The original seventh iterate retains the stable dynamics. *)

(** 原第七次迭代保留稳定动力学。 *)

Definition BoolPairStableCoreN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := BoolPairIterateN a 7.

(** Respectfulness is inherited from iteration. *)

(** 保相等性继承自迭代。 *)

Global Instance bool_pair_stable_core_proper : Proper (NatEq ==> NatEq) BoolPairStableCoreN.
Proof. intros a b E. exact (bool_pair_iterate_proper a b E 7 7 eq_refl). Qed.

(** The core is the original map after projection to its stable part. *)

(** 核心是原映射复合到稳定部分的投影。 *)

Lemma bool_pair_stable_core_map a
  : BoolPairStableCoreN a ≈N (BoolPairStableProjectorN a ∘Nv a).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableCoreN, BoolPairStableInverseN, BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** Applying the stable inverse twice removes exactly the transient part. *)

(** 应用稳定逆两次恰去除暂态部分。 *)

Lemma bool_pair_stable_inverse_inverse a
  : BoolPairStableInverseN (BoolPairStableInverseN a) ≈N BoolPairStableCoreN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableCoreN, BoolPairStableInverseN, BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** Applying normalization twice makes no further change. *)

(** 规范化应用两次不再变化。 *)

Lemma bool_pair_stable_core_idempotent a
  : BoolPairStableCoreN (BoolPairStableCoreN a) ≈N BoolPairStableCoreN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableCoreN, BoolPairStableInverseN, BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The core retains the original stable inverse. *)

(** 核心保留原稳定逆。 *)

Lemma bool_pair_stable_core_inverse a
  : BoolPairStableInverseN (BoolPairStableCoreN a) ≈N BoolPairStableInverseN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableCoreN, BoolPairStableInverseN, BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The core retains the original stable projector. *)

(** 核心保留原稳定投影。 *)

Lemma bool_pair_stable_core_projector a
  : BoolPairStableProjectorN (BoolPairStableCoreN a) ≈N BoolPairStableProjectorN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableCoreN, BoolPairStableInverseN, BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The original stable inverse is a reflexive inverse on the core. *)

(** 原稳定逆在核心上满足反身逆方程。 *)

Lemma bool_pair_stable_core_sandwich a
  : ((BoolPairStableCoreN a ∘Nv BoolPairStableInverseN a) ∘Nv BoolPairStableCoreN a) ≈N BoolPairStableCoreN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairStableCoreN, BoolPairStableInverseN, BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The original map is fixed by normalization exactly when the stable
    inverse also satisfies the other reflexive inverse equation. *)

(** 原映射被规范化固定，当且仅当稳定逆也满足另一反身逆方程。 *)

Lemma bool_pair_stable_core_fixed_iff a
  : (BoolPairStableCoreN a ≈N a) ↔
    (((a ∘Nv BoolPairStableInverseN a) ∘Nv a) ≈N a).
Proof.
  split; intro H.
  - transitivity (BoolPairStableCoreN a); [|exact H].
    rewrite bool_pair_stable_inverse_r. symmetry. apply bool_pair_stable_core_map.
  - transitivity ((a ∘Nv BoolPairStableInverseN a) ∘Nv a); [|exact H].
    rewrite bool_pair_stable_inverse_r. apply bool_pair_stable_core_map.
Qed.
