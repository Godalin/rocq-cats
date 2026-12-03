From Cats Require Export Instance.Bool.CocyclePairCentralizerPolynomial.
From Cats Require Import Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * The Double Commutant in the Finite Boolean-Pair Model

    Include the scalar boundary without choosing an algebra structure.
    All comparisons use original coefficient codes or specified NatEq. *)

(** * 有限 Boolean 对模型中的双交换子

    包含标量边界而不选择代数结构。全部比较使用原系数编码或指定 NatEq。 *)

(** Commuting with the original projection and nilpotent already forces a
    coefficient map to be scalar. These are tests, not chosen generators. *)

(** 与原投影及幂零映射交换已迫使系数映射为标量；它们是检验，不是所选生成元。 *)

Lemma bool_pair_end_center (d : BoolPairEndCode)
  (P : BoolPairEndComp d BoolPairEndProjection = BoolPairEndComp BoolPairEndProjection d)
  (N : BoolPairEndComp d BoolPairNilpotentCode = BoolPairEndComp BoolPairNilpotentCode d)
  : d = BoolPairEndZero ∨ d = BoolPairEndId.
Proof.
  destruct d as [[a b][e f]]. destruct a,b,e,f;
    vm_compute in *; intuition congruence.
Qed.

(** A code in the double commutant is exactly one of the four original
    polynomial expressions. Non-scalar completeness is reused, not reproved. *)

(** 双交换子中的编码恰为四个原多项式表达式之一；复用而不重证非标量完备性。 *)

Lemma bool_pair_end_bicommutant (c b : BoolPairEndCode)
  : (∀ d : BoolPairEndCode,
      BoolPairEndComp c d = BoolPairEndComp d c →
      BoolPairEndComp b d = BoolPairEndComp d b) ↔
    b = BoolPairEndZero ∨ b = BoolPairEndId ∨ b = c ∨ b = BoolPairEndXor c BoolPairEndId.
Proof.
  split.
  - intro H.
    assert (K : BoolPairEndComp c b = BoolPairEndComp b c).
    { symmetry. exact (H c eq_refl). }
    destruct c as [[a r][s t]]. destruct a,r,s,t;
      try (match type of K with
      | BoolPairEndComp ?c b = _ =>
        exact (fst (bool_pair_end_commuting_polynomial c b ltac:(discriminate) ltac:(discriminate)) K)
      end).
    all: destruct (bool_pair_end_center b (H BoolPairEndProjection eq_refl) (H BoolPairNilpotentCode eq_refl)) as [L|L];
      [left | right; left]; exact L.
  - intros [H|[H|[H|H]]] d E; subst b;
      destruct c as [[a r][s t]], d as [[g h][i j]];
      destruct a,r,s,t,g,h,i,j; vm_compute in *; congruence.
Qed.

(** ** Double Commutation of Actual Maps

    Quantify over supplied actual maps, transporting only their specified
    equality. No common choice of representatives is required. *)

(** ** 实际映射的双交换性

    量化给定实际映射，仅运输其指定相等；不要求共同代表选择。 *)

Section Actual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).

(** The full double commutant is the same four-map family even at the scalar boundary. *)

(** 即使在标量边界，完整双交换子仍为同一四映射族。 *)

Lemma bool_pair_bicommutant
  : (∀ h : BoolPairCocycleModel ⇒ BoolPairCocycleModel,
      (a ∘Nv h) ≈N (h ∘Nv a) → (b ∘Nv h) ≈N (h ∘Nv b)) ↔
    b ≈N BoolPairEndDecode BoolPairEndZero ∨ b ≈N IdN ∨ b ≈N a ∨ b ≈N BoolPairSumN a IdN.
Proof.
  split.
  - intro H.
    assert (K : ∀ d, BoolPairEndComp (BoolPairEndEncode a) d = BoolPairEndComp d (BoolPairEndEncode a) →
      BoolPairEndComp (BoolPairEndEncode b) d = BoolPairEndComp d (BoolPairEndEncode b)).
    { intros d E.
      assert (L : (a ∘Nv BoolPairEndDecode d) ≈N (BoolPairEndDecode d ∘Nv a)).
      { apply (snd (bool_pair_end_code_eq_iff _ _)).
        repeat rewrite bool_pair_end_encode_comp. repeat rewrite bool_pair_end_encode_decode. exact E. }
      pose proof (H _ L) as M. apply (fst (bool_pair_end_code_eq_iff _ _)) in M.
      repeat rewrite bool_pair_end_encode_comp in M. repeat rewrite bool_pair_end_encode_decode in M. exact M. }
    destruct (fst (bool_pair_end_bicommutant _ _) K) as [E|[E|[E|E]]].
    + left. apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_end_encode_decode. exact E.
    + right; left. apply (snd (bool_pair_end_code_eq_iff _ _)). exact E.
    + right; right; left. apply (snd (bool_pair_end_code_eq_iff _ _)). exact E.
    + right; right; right. apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_sum_encode. exact E.
  - intro H.
    assert (K : BoolPairEndEncode b = BoolPairEndZero ∨ BoolPairEndEncode b = BoolPairEndId ∨
      BoolPairEndEncode b = BoolPairEndEncode a ∨
      BoolPairEndEncode b = BoolPairEndXor (BoolPairEndEncode a) BoolPairEndId).
    { destruct H as [H|[H|[H|H]]]; apply (fst (bool_pair_end_code_eq_iff _ _)) in H.
      - left. rewrite bool_pair_end_encode_decode in H. exact H.
      - right; left. exact H.
      - right; right; left. exact H.
      - right; right; right. rewrite bool_pair_sum_encode in H. exact H. }
    intros h E. apply (snd (bool_pair_end_code_eq_iff _ _)).
    repeat rewrite bool_pair_end_encode_comp.
    apply (snd (bool_pair_end_bicommutant _ _) K).
    apply (fst (bool_pair_end_code_eq_iff _ _)) in E.
    repeat rewrite bool_pair_end_encode_comp in E. exact E.
Qed.

End Actual.
