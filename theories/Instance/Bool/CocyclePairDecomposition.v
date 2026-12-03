From Cats Require Export Instance.Bool.CocyclePairStableCore
 Instance.Set.Simplicial.Cocycle.Pointwise.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Stable and Square-Zero Parts of the Original Boolean-Pair Maps

    Instantiate the general pointwise operation on the existing xor
    multiplication. No ring/code bundle, default structure or image is chosen. *)

(** * 原 Boolean 对映射的稳定及平方零部分

    在已有异或乘法上实例化一般点态运算；不选择环、编码 bundle、默认结构或像。 *)

(** Explicit commutativity evidence for the same original multiplication, not a default. *)

(** 同一原乘法的显式交换性证据，不作为默认。 *)

Program Definition BoolPairMonoid_IsCommMagma : IsCommMagma BoolPairMonoid
  := {|mul_comm x y := _|}.
Next Obligation.
  destruct x as [a b], y as [c d]. destruct a,b,c,d; split; reflexivity.
Qed.

(** Use general cocycle multiplication as Boolean-pair pointwise addition. *)

(** 使用一般 cocycle 乘法作为 Boolean 对点态加法。 *)

Definition BoolPairSumN (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := CocyclePointwiseMulN BoolPairMonoid BoolPairMonoid_IsCommMagma a b.

(** Respectfulness is inherited from the general operation. *)

(** 保相等性继承自一般运算。 *)

Global Instance bool_pair_sum_proper : Proper (NatEq ==> NatEq ==> NatEq) BoolPairSumN.
Proof. unfold BoolPairSumN. apply cocycle_pointwise_mul_proper. Qed.

(** Native xor on the two original coefficient columns, without a code algebra bundle. *)

(** 在两个原系数列上作原生异或，不构造编码代数 bundle。 *)

Definition BoolPairEndXor (c d : BoolPairEndCode) : BoolPairEndCode
  := ((xorb (fst (fst c)) (fst (fst d)), xorb (snd (fst c)) (snd (fst d))),
      (xorb (fst (snd c)) (fst (snd d)), xorb (snd (snd c)) (snd (snd d)))).

(** Actual addition retains the original coefficient images. *)

(** 实际加法保留原系数像。 *)

Lemma bool_pair_sum_encode a b
  : BoolPairEndEncode (BoolPairSumN a b) = BoolPairEndXor (BoolPairEndEncode a) (BoolPairEndEncode b).
Proof. reflexivity. Qed.

(** Retain the original map plus its original stable core as the transient part. *)

(** 保留原映射与其原稳定核之和作为暂态部分。 *)

Definition BoolPairTransientN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := BoolPairSumN a (BoolPairStableCoreN a).

(** Recombine the two parts to recover the supplied original map. *)

(** 合并两部分，恢复给定原映射。 *)

Lemma bool_pair_stable_transient_reconstruct a
  : BoolPairSumN (BoolPairStableCoreN a) (BoolPairTransientN a) ≈N a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_sum_encode.
  repeat rewrite bool_pair_iterate_encode.
  repeat rewrite bool_pair_end_encode_decode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The original transient part is square-zero. *)

(** 原暂态部分的平方为零。 *)

Lemma bool_pair_transient_square_zero a
  : (BoolPairTransientN a ∘Nv BoolPairTransientN a) ≈N BoolPairEndDecode BoolPairEndZero.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_sum_encode.
  repeat rewrite bool_pair_iterate_encode.
  repeat rewrite bool_pair_end_encode_decode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The stable part annihilates the transient part. *)

(** 稳定部分消去暂态部分。 *)

Lemma bool_pair_stable_transient_annihilate_l a
  : (BoolPairStableCoreN a ∘Nv BoolPairTransientN a) ≈N BoolPairEndDecode BoolPairEndZero.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_sum_encode.
  repeat rewrite bool_pair_iterate_encode.
  repeat rewrite bool_pair_end_encode_decode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The same annihilation holds in the opposite composition order. *)

(** 相反复合次序下也有同一消去。 *)

Lemma bool_pair_stable_transient_annihilate_r a
  : (BoolPairTransientN a ∘Nv BoolPairStableCoreN a) ≈N BoolPairEndDecode BoolPairEndZero.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_sum_encode.
  repeat rewrite bool_pair_iterate_encode.
  repeat rewrite bool_pair_end_encode_decode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.
