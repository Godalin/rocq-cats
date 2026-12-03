From Cats Require Export Instance.Bool.CocyclePairCentralizerClosure.
From Cats Require Import Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits Cat.Core Cat.Functor.Core Cat.Natural.

(** * Four Polynomial Maps in a Non-Scalar Commutant

    This finite model statement uses the original coefficient codes and
    pointwise sum. Scalar maps are explicitly excluded; no algebra is selected. *)

(** * 非标量交换子中的四个多项式映射

    此有限模型命题使用原系数编码及点态和。显式排除标量映射，不选择代数结构。 *)

(** A non-scalar two-dimensional Boolean matrix has precisely these four
    commuting matrices. The statement retains the supplied native codes. *)

(** 二维 Boolean 非标量矩阵恰有以下四个交换矩阵；命题保留给定原生编码。 *)

Lemma bool_pair_end_commuting_polynomial (c d : BoolPairEndCode)
  (Z : c <> BoolPairEndZero) (I : c <> BoolPairEndId)
  : BoolPairEndComp c d = BoolPairEndComp d c ↔
    d = BoolPairEndZero ∨ d = BoolPairEndId ∨ d = c ∨ d = BoolPairEndXor c BoolPairEndId.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; vm_compute in *; intuition congruence.
Qed.

(** ** Actual Maps and Specified Equality

    Recover the original maps from their coefficients, not by record equality. *)

(** ** 实际映射及指定相等

    从系数恢复原映射，不使用记录相等。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Z : ¬ a ≈N BoolPairEndDecode BoolPairEndZero)
  (I : ¬ a ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel)).

(** The four polynomial descriptions classify every given commuting actual map. *)

(** 四个多项式描述分类每个给定交换实际映射。 *)

Lemma bool_pair_commuting_polynomial (h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : (a ∘Nv h) ≈N (h ∘Nv a) ↔
    h ≈N BoolPairEndDecode BoolPairEndZero ∨ h ≈N IdN ∨ h ≈N a ∨ h ≈N BoolPairSumN a IdN.
Proof.
  assert (Zc : BoolPairEndEncode a <> BoolPairEndZero).
  { intro E. assert (K : a ≈N BoolPairEndDecode BoolPairEndZero).
    { apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_end_encode_decode. exact E. }
    destruct (Z K). }
  assert (Ic : BoolPairEndEncode a <> BoolPairEndId).
  { intro E. assert (K : a ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel)).
    { apply (snd (bool_pair_end_code_eq_iff _ _)). exact E. } destruct (I K). }
  split.
  - intro H. apply (fst (bool_pair_end_code_eq_iff _ _)) in H.
    repeat rewrite bool_pair_end_encode_comp in H.
    destruct (fst (bool_pair_end_commuting_polynomial _ _ Zc Ic) H) as [E|[E|[E|E]]].
    + left. apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_end_encode_decode. exact E.
    + right; left. apply (snd (bool_pair_end_code_eq_iff _ _)). exact E.
    + right; right; left. apply (snd (bool_pair_end_code_eq_iff _ _)). exact E.
    + right; right; right. apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_sum_encode. exact E.
  - intro H. apply (snd (bool_pair_end_code_eq_iff _ _)).
    repeat rewrite bool_pair_end_encode_comp.
    apply (snd (bool_pair_end_commuting_polynomial _ _ Zc Ic)).
    destruct H as [H|[H|[H|H]]]; apply (fst (bool_pair_end_code_eq_iff _ _)) in H.
    + left. rewrite bool_pair_end_encode_decode in H. exact H.
    + right; left. exact H.
    + right; right; left. exact H.
    + right; right; right. rewrite bool_pair_sum_encode in H. exact H.
Qed.

(** Every two members commute; this is stronger than closure under composition. *)

(** 任意两个成员交换；此结论强于复合闭合性。 *)

Lemma bool_pair_commutant_comm (h k : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv h) ≈N (h ∘Nv a)) (K : (a ∘Nv k) ≈N (k ∘Nv a))
  : (h ∘Nv k) ≈N (k ∘Nv h).
Proof.
  apply (fst (bool_pair_commuting_polynomial h)) in H.
  apply (fst (bool_pair_commuting_polynomial k)) in K.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp.
  destruct H as [H|[H|[H|H]]], K as [K|[K|[K|K]]];
    apply (fst (bool_pair_end_code_eq_iff _ _)) in H;
    apply (fst (bool_pair_end_code_eq_iff _ _)) in K;
    rewrite H, K;
    repeat rewrite bool_pair_end_encode_decode;
    repeat rewrite bool_pair_sum_encode;
    destruct (BoolPairEndEncode a) as [[r s][t u]];
    destruct r,s,t,u; reflexivity.
Qed.

End Actual.
