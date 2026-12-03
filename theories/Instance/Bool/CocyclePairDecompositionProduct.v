From Cats Require Export Instance.Bool.CocyclePairCanonicalDecomposition.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Composing the Canonical Boolean-Pair Decomposition

    Require the original maps to commute. The product of their transient
    parts vanishes in this finite two-dimensional model; no such statement
    for arbitrary coefficient models or shared power algebra is asserted. *)

(** * 规范 Boolean 对分解的复合

    要求原映射交换。在此有限二维模型中，两暂态部分的乘积为零；
    不对任意系数模型或共享幂代数断言此性质。 *)

(** Native multiplication compares the same original powers and xor data. *)

(** 原生乘法比较同一原幂及异或数据。 *)

Lemma bool_pair_end_decomposition_product (c d : BoolPairEndCode)
  (H : BoolPairEndComp c d = BoolPairEndComp d c)
  : let s := BoolPairEndPower c 7 in
    let t := BoolPairEndPower d 7 in
    BoolPairEndPower (BoolPairEndComp c d) 7 = BoolPairEndComp s t ∧
    BoolPairEndXor (BoolPairEndComp c d) (BoolPairEndPower (BoolPairEndComp c d) 7) =
      BoolPairEndXor (BoolPairEndComp s (BoolPairEndXor d t))
        (BoolPairEndComp (BoolPairEndXor c s) t) ∧
    BoolPairEndComp (BoolPairEndXor c s) (BoolPairEndXor d t) = BoolPairEndZero.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in H; try discriminate H; vm_compute; (split; [reflexivity | split; reflexivity]).
Qed.

(** ** Supplied Commuting Actual Maps

    Use their given commutation witness and compare only original NatEq actions. *)

(** ** 给定交换实际映射

    使用其给定交换见证，仅比较原 NatEq 作用。 *)

Section Actual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv b) ≈N (b ∘Nv a)).

(** The stable core preserves commuting composition. *)

(** 稳定核保持交换复合。 *)

Lemma bool_pair_stable_core_comp
  : BoolPairStableCoreN (a ∘Nv b) ≈N (BoolPairStableCoreN a ∘Nv BoolPairStableCoreN b).
Proof.
  pose proof (bool_pair_end_encode_proper _ _ H) as E.
  repeat rewrite bool_pair_end_encode_comp in E.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat first [rewrite bool_pair_sum_encode | rewrite bool_pair_iterate_encode
    | rewrite bool_pair_end_encode_comp | rewrite bool_pair_end_encode_decode].
  exact (fst (bool_pair_end_decomposition_product _ _ E)).
Qed.

(** The transient product consists of the two original mixed terms. *)

(** 复合的暂态由两个原混合项组成。 *)

Lemma bool_pair_transient_comp
  : BoolPairTransientN (a ∘Nv b) ≈N BoolPairSumN
      (BoolPairStableCoreN a ∘Nv BoolPairTransientN b)
      (BoolPairTransientN a ∘Nv BoolPairStableCoreN b).
Proof.
  pose proof (bool_pair_end_encode_proper _ _ H) as E.
  repeat rewrite bool_pair_end_encode_comp in E.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat first [rewrite bool_pair_sum_encode | rewrite bool_pair_iterate_encode
    | rewrite bool_pair_end_encode_comp | rewrite bool_pair_end_encode_decode].
  exact (fst (snd (bool_pair_end_decomposition_product _ _ E))).
Qed.

(** The two commuting transients annihilate in this model. *)

(** 两个交换暂态在此模型中相乘为零。 *)

Lemma bool_pair_transient_product_zero
  : (BoolPairTransientN a ∘Nv BoolPairTransientN b) ≈N BoolPairEndDecode BoolPairEndZero.
Proof.
  pose proof (bool_pair_end_encode_proper _ _ H) as E.
  repeat rewrite bool_pair_end_encode_comp in E.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  unfold BoolPairTransientN, BoolPairStableCoreN.
  repeat first [rewrite bool_pair_sum_encode | rewrite bool_pair_iterate_encode
    | rewrite bool_pair_end_encode_comp | rewrite bool_pair_end_encode_decode].
  exact (snd (snd (bool_pair_end_decomposition_product _ _ E))).
Qed.

End Actual.
