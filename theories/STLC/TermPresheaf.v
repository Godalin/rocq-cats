From Cats Require Import
  STLC.Category
  STLC.RenamingCategory
  STLC.NormalPresheaf
  Cat.Functor.Core
  Cat.Natural
  Cat.Presheaf.Core.
From Cats.Set.Category Require Import
  Core
  Hom.

(** * Raw Terms under All Substitutions *)

(** * 全部代换作用下的原始项 *)

(** ** Singleton representability of raw terms

    Keep actual terms as carriers and beta/eta derivations as equality.
    Only syntax is reindexed here; no semantic or realization action is
    assumed. Singleton assignments represent this same term presheaf. *)

(** ** 原始项的单变量可表性

    保留实际项载体及作为相等的 βη 推导。这里只对语法重索引，
    不假设语义或实现关系的作用；单变量赋值表示同一项预层。 *)

Section TermPresheaf.
Universes b e l.
Context {B : Type@{b}}.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.
Let C := CtxCat@{b e l} B.

(** Actual simultaneous substitution acts on the raw term setoid.
    The auxiliary respectful-map bound [k] is independent of [e] and [l].
    Reuse the original function, but package its preservation pointwise
    at this bound; reusing the native map package would identify bounds. *)

(** 实际同时代换作用于原始项广集。辅助保相等映射界 [k] 独立于 [e] 与 [l]。
    复用原函数，但在此界逐点打包保持律；直接复用原生映射包将合并界限。 *)

Program Definition TmSubstitutionPsh@{k +} (A : Ty B)
  : Fct (C^op) SetCat@{b e _ k}
  := MakeFct
    {|fobj Γ := TmS@{b e} Γ A
    ; fmap _ _ σ := MakeFunS_resp
        {|resp_func := tm_subst_resp@{b e l} σ
        ; resp_proper t u H := tm_eq_subst@{b e l} H _ σ
        |}
    ; isFct :=
        {|fmap_proper _ _ σ τ H t := subst_tm_ext@{b e l} t _ σ τ H
        ; fmap_id _ t := tm_eq_of_eq@{b e b} (subst_id t)
        ; fmap_comp _ _ _ σ τ t :=
            tm_eq_of_eq@{b e b} (eq_sym (subst_comp t _ _ τ σ))
        |}
    |}.

(** Read the newest component of a singleton assignment. *)

(** 读取单变量赋值的最新分量。 *)

Program Definition SingletonTermN (A : Ty B)
  : @ℎ2F C (∅ ▻ A) ⇒ TmSubstitutionPsh A
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func σ := σ A 𝟘|}|}
    {|nat_naturality := _|}.
Next Obligation. intros σ τ H. exact (H A 𝟘). Qed.
Next Obligation. intros σ. reflexivity. Qed.

(** Reconstruct an assignment from its actual term, without selecting a
    quotient representative. *)

(** 从实际项重构赋值，无须选择商代表。 *)

Program Definition TermSingletonN (A : Ty B)
  : TmSubstitutionPsh A ⇒ @ℎ2F C (∅ ▻ A)
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func t := sub_empty ▻Sub t|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros t u H V [x | x]; [destruct x | destruct x]. exact H.
Qed.
Next Obligation.
  intros t V [x | x]; [destruct x | destruct x]. reflexivity.
Qed.

(** The two presentations are naturally isomorphic with their native
    equality witnesses; no equality of assignment functions is required. *)

(** 两种呈现保留原生相等见证并自然同构，不要求赋值函数相等。 *)

Definition singleton_term_nat_iso (A : Ty B)
  : @ℎ2F C (∅ ▻ A) ≅N TmSubstitutionPsh A.
Proof.
  exists (SingletonTermN A). intros Γ. exists (TermSingletonN A Γ). split.
  - intros σ V [x | x]; [destruct x | destruct x]. reflexivity.
  - intros t. reflexivity.
Defined.

(** Restriction along the actual renaming inclusion recovers the existing
    term presheaf. Identity components compare the operations, not law records. *)

(** 沿实际重命名包含作限制，恢复已有项预层；恒等分量比较运算，而非定律记录。 *)

Program Definition TermRenamingRestrictionN@{r +} (A : Ty B)
  : (TmSubstitutionPsh A ∘F
      (RenamingToContextF@{b r e l _ _ _ _ _ _} B)^opF) ⇒
    (TmRenamingPsh A : Fct ((RenamingCat B : Cat@{b b r l l})^op)
      SetCat@{b e _ e})
  := MakeNat {|nt Γ := id_resp|} {|nat_naturality := _|}.
Next Obligation. intros t. apply tm_eq_of_eq@{b e b}. apply subst_ren. Qed.

(** The comparison keeps each actual term unchanged in both directions. *)

(** 此比较双向保持每个实际项不变。 *)

Definition term_renaming_restriction_iso@{r +} (A : Ty B)
  : (TmSubstitutionPsh A ∘F
      (RenamingToContextF@{b r e l _ _ _ _ _ _} B)^opF) ≅N
    (TmRenamingPsh A : Fct ((RenamingCat B : Cat@{b b r l l})^op)
      SetCat@{b e _ e}).
Proof.
  exists (TermRenamingRestrictionN A). intros Γ. exists id_resp.
  split; intros t; reflexivity.
Defined.

(** Reverse the singleton representation. Its two arrows
    assign a term to the sole variable and read it back. *)

(** 反转单变量表示同构。两个方向分别给唯一变量赋项和读回该项。 *)

Definition term_representation_iso (A : Ty B)
  : TmSubstitutionPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A).
Proof.
  pose (i := singleton_term_nat_iso A).
  apply iso_symm. exact (i.1; nat_iso_is_iso i.1 i.2).
Defined.

End TermPresheaf.
