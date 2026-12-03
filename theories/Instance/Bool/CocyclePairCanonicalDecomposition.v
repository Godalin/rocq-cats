From Cats Require Export Instance.Bool.CocyclePairDecomposition.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocyclePairIntertwining Cat.Core Cat.Functor.Core Cat.Natural.

(** * Canonical Stable and Square-Zero Parts

    Compare given candidate data by specified equality. The actual
    decomposition is unique and is preserved by supplied intertwiners;
    no new structure or default is selected. *)

(** * 规范稳定及平方零部分

    按指定相等比较给定候选数据。实际分解唯一，且由给定交织映射保持；
    不选择新结构或默认。 *)

(** Native uniqueness retains the supplied two finite coefficient codes. *)

(** 原生唯一性保留给定的两个有限系数编码。 *)

Lemma bool_pair_end_decomposition_unique (c d : BoolPairEndCode)
  (S : BoolPairEndPower c 7 = c)
  (N : BoolPairEndComp d d = BoolPairEndZero)
  (L : BoolPairEndComp c d = BoolPairEndZero)
  (R : BoolPairEndComp d c = BoolPairEndZero)
  : c = BoolPairEndPower (BoolPairEndXor c d) 7 ∧
    d = BoolPairEndXor (BoolPairEndXor c d) (BoolPairEndPower (BoolPairEndXor c d) 7).
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in S,N,L,R; try discriminate S;
    try discriminate N; try discriminate L; try discriminate R; split; reflexivity.
Qed.

(** ** Given Actual Candidate Parts

    Keep the original reconstruction and all specified boundary witnesses. *)

(** ** 给定实际候选部分

    保留原重构方程及全部指定边界见证。 *)

Section Candidates.
Context (a s t : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : BoolPairSumN s t ≈N a)
  (S : BoolPairStableCoreN s ≈N s)
  (N : (t ∘Nv t) ≈N BoolPairEndDecode BoolPairEndZero)
  (L : (s ∘Nv t) ≈N BoolPairEndDecode BoolPairEndZero)
  (R : (t ∘Nv s) ≈N BoolPairEndDecode BoolPairEndZero).

(** The supplied stable and transient parts agree with the original canonical parts. *)

(** 给定稳定及暂态部分与原规范部分一致。 *)

Lemma bool_pair_decomposition_unique
  : s ≈N BoolPairStableCoreN a ∧ t ≈N BoolPairTransientN a.
Proof.
  apply (fst (bool_pair_end_code_eq_iff _ _)) in E,S,N,L,R.
  rewrite bool_pair_sum_encode in E.
  unfold BoolPairStableCoreN in S. rewrite bool_pair_iterate_encode in S.
  repeat rewrite bool_pair_end_encode_comp in N,L,R.
  repeat rewrite bool_pair_end_encode_decode in N,L,R.
  pose proof (bool_pair_end_decomposition_unique _ _ S N L R) as [U V].
  rewrite E in U,V. split.
  - apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableCoreN.
    rewrite bool_pair_iterate_encode. exact U.
  - apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairTransientN.
    rewrite bool_pair_sum_encode. unfold BoolPairStableCoreN.
    rewrite bool_pair_iterate_encode. exact V.
Qed.

End Candidates.

(** ** Actual Map Compatibility

    Coefficient recovery allows the general multiplication-preservation law
    to apply to arbitrary actual maps of this model. *)

(** ** 实际映射相容性

    系数恢复使一般乘法保持律适用于此模型的任意实际映射。 *)

(** Any supplied actual map preserves the original pointwise sum. *)

(** 任意给定实际映射保持原点态和。 *)

Lemma bool_pair_sum_postcompose (a b h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : (h ∘Nv BoolPairSumN a b) ≈N BoolPairSumN (h ∘Nv a) (h ∘Nv b).
Proof.
  unfold BoolPairSumN. rewrite <- (cocycle_map_recovery_η h).
  apply cocycle_pointwise_mul_postcompose.
Qed.

(** An actual intertwiner preserves the original transient part as well as the stable part. *)

(** 实际交织映射除保持稳定部分外，也保持原暂态部分。 *)

Lemma bool_pair_transient_intertwine (a b h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : (h ∘Nv a) ≈N (b ∘Nv h))
  : (h ∘Nv BoolPairTransientN a) ≈N (BoolPairTransientN b ∘Nv h).
Proof.
  pose proof (bool_pair_iterate_intertwine a b h E 7) as K.
  change ((h ∘Nv BoolPairStableCoreN a) ≈N (BoolPairStableCoreN b ∘Nv h)) in K.
  unfold BoolPairTransientN. rewrite bool_pair_sum_postcompose, E, K.
  symmetry. exact (cocycle_pointwise_mul_precompose BoolPairMonoid BoolPairMonoid_IsCommMagma b
    (BoolPairStableCoreN b) h).
Qed.
