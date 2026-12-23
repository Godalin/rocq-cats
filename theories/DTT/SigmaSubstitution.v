From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Pullback
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Sigma.

(** * Reindexing Fixed Sum Candidates

    Fix a candidate and one substitution. Display pullbacks and the supplied
    comparison determine a new candidate; no global sum choice is made. *)

(** * 重索引固定和候选

    固定候选及一次替换。展示拉回与给定比较确定新候选，不作全局和选择。 *)

Section SigmaSubstitution.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ : C} (σ : Hom Δ Γ) {A S : Ty T Γ}
  {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type T A S B).

(** Paste the two given display squares using only the accepted general laws. *)

(** 仅用已接收的一般定律粘合两个给定展示方形。 *)

Let sigma_double_pullback
  : is_pullback σ (context_proj T A ∘ context_proj T B)
      (Δ ▹[T] A[σ]Ty[T] ▹[T] B[σ^+[T, A]]Ty[T])
      (context_proj T A[σ]Ty[T] ∘ context_proj T B[σ^+[T, A]]Ty[T])
      ((σ^+[T, A])^+[T, B])
  := pullback_swap (pullback_comp
      (pullback_swap (context_lift_pullback T σ A))
      (pullback_swap (context_lift_pullback T σ^+[T, A] B))).

(** The single extension square has the same cospan after the given comparison. *)

(** 单次扩张方形通过给定比较后具有同一余跨度。 *)

Let sigma_single_pullback
  : is_pullback σ (context_proj T A ∘ context_proj T B)
      (Δ ▹[T] S[σ]Ty[T]) (context_proj T S[σ]Ty[T]) (HS.1.1 ∘ σ^+[T, S])
  := pullback_swap (pullback_base_iso HS.1.1 HS.1.2 (symmetry HS.2)
      (pullback_swap (context_lift_pullback T σ S))).

(** The existing uniqueness comparison retains the two chosen mediators. *)

(** 已有唯一性比较保留两个选定中介。 *)

Definition sigma_reindex_iso
  : (Δ ▹[T] S[σ]Ty[T]) ≅ (Δ ▹[T] A[σ]Ty[T] ▹[T] B[σ^+[T, A]]Ty[T])
  := pullback_unique sigma_single_pullback sigma_double_pullback.

(** Its two projection equations include the actual upper comparison square.
    They read the mediators of transparent [pullback_unique], without
    reconstructing either universal property. *)

(** 其两个投影方程包含实际的上方比较方形，读取透明 [pullback_unique] 的中介，
    不重新构造任一泛性质。 *)

Theorem sigma_reindex_square
  : (context_proj T A[σ]Ty[T] ∘ context_proj T B[σ^+[T, A]]Ty[T])
      ∘ sigma_reindex_iso.1 ≈ context_proj T S[σ]Ty[T]
    ∧ (σ^+[T, A])^+[T, B] ∘ sigma_reindex_iso.1 ≈ HS.1.1 ∘ σ^+[T, S].
Proof.
  unfold sigma_reindex_iso, pullback_unique.
  destruct sigma_single_pullback as [H1 U1].
  destruct sigma_double_pullback as [H2 U2].
  destruct (U1 _ _ _ H2) as [m [Hm Hu]].
  destruct (U2 _ _ _ H1) as [n [Hn Hv]].
  destruct Hm as [Hm1 Hm2]. destruct Hn as [Hn1 Hn2].
  exact (Hn1, Hn2).
Qed.

(** Reindexing supplies a candidate with the original substituted codes and
    the second type indexed along the actual first display lift. *)

(** 重索引给出候选，保留原替换代码，第二类型沿实际首展示提升索引。 *)

Definition sigma_type_sub
  : is_sigma_type T A[σ]Ty[T] S[σ]Ty[T] B[σ^+[T, A]]Ty[T]
  := (sigma_reindex_iso; fst sigma_reindex_square).

(** The specified inverse comparison has the corresponding commuting square. *)

(** 指定逆比较具有对应的交换方形。 *)

Definition sigma_reindex_inverse_square
  : σ^+[T, S] ∘ sigma_reindex_iso.2.1 ≈ HS.1.2.1 ∘ (σ^+[T, A])^+[T, B]
  := symmetry (iso_square_inv sigma_reindex_iso HS.1 σ^+[T, S]
      (σ^+[T, A])^+[T, B] (symmetry (snd sigma_reindex_square))).

(** Universal pairing commutes with reindexing at every source context,
    retaining the second coordinate's specified composition conversion. *)

(** 泛配对在任意源上下文上与重索引交换，保留第二坐标的指定复合转换。 *)

Theorem sigma_type_sub_pair {Θ : C} (h : Hom Θ (Δ ▹[T] A[σ]Ty[T]))
    (b : Tm T Θ B[σ^+[T, A]]Ty[T][h]Ty[T])
  : σ^+[T, S] ∘ sigma_pair_arrow T sigma_type_sub h b ≈
      sigma_pair_arrow T HS (σ^+[T, A] ∘ h)
        (ty_sub_comp T σ^+[T, A] h B ▸[T] b).
Proof.
  unfold sigma_pair_arrow. change (σ^+[T, S] ∘ (sigma_reindex_iso.2.1 ∘ ⟨h; b⟩[T, B[σ^+[T, A]]Ty[T]])
    ≈ HS.1.2.1 ∘ ⟨σ^+[T, A] ∘ h; ty_sub_comp T σ^+[T, A] h B ▸[T] b⟩[T, B]).
  rewrite <- comp_assoc, sigma_reindex_inverse_square, comp_assoc.
  apply comp_l. apply context_lift_pair.
Qed.

End SigmaSubstitution.
