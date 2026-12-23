From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Cat.Pullback.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Context.Conversion
  DTT.Sigma
  DTT.SigmaSubstitution.

(** * Detecting Maps into a Double Display Pullback

    Fix chosen context extensions and a base substitution. Two successive
    display pullbacks detect arrows by their composite base projection and
    their upper double lift. No new pullback or pasting operation is chosen. *)

(** * 检测到双重展示拉回的映射

    固定选定上下文扩张及基底替换。两个连续展示拉回通过复合基底投影及上方双重
    提升检测箭头；不选择新的拉回或粘合运算。 *)

Section DoubleLiftDetection.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ : C} (σ : Hom Δ Γ) (A : Ty T Γ) (B : Ty T (Γ ▹[T] A)).

(** Joint monicity follows by using each existing display pullback once. *)

(** 对每个已有展示拉回各使用一次，即得联合单射性。 *)

Theorem context_double_lift_hom_ext {Ξ : C}
    (u v : Hom Ξ (Δ ▹[T] A[σ]Ty[T] ▹[T] B[σ^+[T, A]]Ty[T]))
    (Hbase : (context_proj T A[σ]Ty[T] ∘ context_proj T B[σ^+[T, A]]Ty[T]) ∘ u
      ≈ (context_proj T A[σ]Ty[T] ∘ context_proj T B[σ^+[T, A]]Ty[T]) ∘ v)
    (Hupper : (σ^+[T, A])^+[T, B] ∘ u ≈ (σ^+[T, A])^+[T, B] ∘ v)
  : u ≈ v.
Proof.
  apply (pullback_hom_ext (context_lift_pullback T σ^+[T, A] B)).
  - apply (pullback_hom_ext (context_lift_pullback T σ A)).
    + rewrite <- !comp_assoc. exact Hbase.
    + rewrite <- !comp_assoc, <- context_lift_proj, !comp_assoc.
      apply comp_l. exact Hupper.
  - exact Hupper.
Qed.

End DoubleLiftDetection.

(** * Composition with a Supplied Double Boundary

    Fix a candidate and two substitutions. A boundary between their iterated
    and composite double extensions is supplied with its projection equations.
    These equations suffice for composition coherence; native type or boundary
    equality, global sum choices and another pasting interface are not needed. *)

(** * 给定双重边界下的复合

    固定候选及两次替换，给定迭代与复合双扩张之间的边界及其投影方程。这些方程
    足以推出复合相干，无需原生类型或边界相等、全局和选择或另一粘合接口。 *)

Section SigmaComposition.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ Θ : C} (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type T A S B).
Let iter := sigma_type_sub T τ (sigma_type_sub T σ HS).
Let direct := sigma_type_sub T (σ ∘ τ) HS.
(** The fixed candidate selects an explicit comparison of the iterated and
    composite double contexts through their single presentations. *)

(** 固定候选通过其单次呈现，显式选择迭代与复合双重上下文的比较。 *)

Definition sigma_composition_iso
  := iso_trans (iso_symm iter.1)
      (iso_trans (context_conv_iso T (ty_sub_comp T σ τ S)) direct.1).

(** The selected double comparison preserves the original base. *)

(** 选定双重比较保持原基底。 *)

Theorem sigma_composition_base
  : (context_proj T A[σ ∘ τ]Ty[T] ∘ context_proj T B[(σ ∘ τ)^+[T, A]]Ty[T])
      ∘ sigma_composition_iso.1 ≈ context_proj T A[σ]Ty[T][τ]Ty[T] ∘
      context_proj T B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T].
Proof.
  change ((context_proj T A[σ ∘ τ]Ty[T] ∘ context_proj T B[(σ ∘ τ)^+[T, A]]Ty[T])
    ∘ ((direct.1.1 ∘ (ty_sub_comp T σ τ S)^Ext[T]) ∘ iter.1.2.1) ≈ context_proj T A[σ]Ty[T][τ]Ty[T] ∘
    context_proj T B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T]).
  rewrite <- !comp_assoc, direct.2, context_conv_proj. exact (sigma_inverse_base T iter).
Qed.

(** Its upper equation reuses both given comparison squares and ordinary
    display-lift composition. The double boundary may depend on the candidate. *)

(** 其上方方程复用两个给定比较方形及普通展示提升复合；双重边界可依赖候选。 *)

Theorem sigma_composition_upper
  : ((σ ∘ τ)^+[T, A])^+[T, B] ∘ sigma_composition_iso.1
      ≈ (σ^+[T, A])^+[T, B] ∘ (τ^+[T, A[σ]Ty[T]])^+[T, B[σ^+[T, A]]Ty[T]].
Proof.
  change (((σ ∘ τ)^+[T, A])^+[T, B] ∘
    ((direct.1.1 ∘ (ty_sub_comp T σ τ S)^Ext[T]) ∘ iter.1.2.1) ≈ (σ^+[T, A])^+[T, B] ∘
    (τ^+[T, A[σ]Ty[T]])^+[T, B[σ^+[T, A]]Ty[T]]).
  transitivity (((HS.1.1 ∘ (σ ∘ τ)^+[T, S]) ∘
    (ty_sub_comp T σ τ S)^Ext[T]) ∘ iter.1.2.1).
  - rewrite <- !comp_assoc. apply comp_r. apply comp_r.
    exact (snd (sigma_reindex_square T (σ ∘ τ) HS)).
  - transitivity (((HS.1.1 ∘ σ^+[T, S]) ∘ τ^+[T, S[σ]Ty[T]]) ∘ iter.1.2.1).
    + apply comp_r. rewrite !comp_assoc. apply comp_l.
      symmetry. exact (context_lift_comp T σ τ S).
    + transitivity (((σ^+[T, A])^+[T, B] ∘
        ((τ^+[T, A[σ]Ty[T]])^+[T, B[σ^+[T, A]]Ty[T]] ∘ iter.1.1)) ∘ iter.1.2.1).
      * apply comp_r.
        transitivity (((σ^+[T, A])^+[T, B] ∘ (sigma_type_sub T σ HS).1.1)
          ∘ τ^+[T, S[σ]Ty[T]]).
        -- apply comp_r. symmetry. exact (snd (sigma_reindex_square T σ HS)).
        -- rewrite comp_assoc. apply comp_l. symmetry.
           exact (snd (sigma_reindex_square T τ (sigma_type_sub T σ HS))).
      * rewrite !comp_assoc, (snd iter.1.2.2), comp_id_r. reflexivity.

Qed.

Context (k : Hom
  (Θ ▹[T] A[σ]Ty[T][τ]Ty[T] ▹[T] B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T])
  (Θ ▹[T] A[σ ∘ τ]Ty[T] ▹[T] B[(σ ∘ τ)^+[T, A]]Ty[T]))
  (Kbase : (context_proj T A[σ ∘ τ]Ty[T] ∘ context_proj T B[(σ ∘ τ)^+[T, A]]Ty[T]) ∘ k
    ≈ context_proj T A[σ]Ty[T][τ]Ty[T] ∘
      context_proj T B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T])
  (Kupper : ((σ ∘ τ)^+[T, A])^+[T, B] ∘ k
    ≈ (σ^+[T, A])^+[T, B] ∘ (τ^+[T, A[σ]Ty[T]])^+[T, B[σ^+[T, A]]Ty[T]]).

(** The two reindex comparisons commute with the given double boundary and
    the specified result-type composition conversion. *)

(** 两个重索引比较与给定双重边界及指定结果类型复合转换交换。 *)

Theorem sigma_composition_square
  : k ∘ iter.1.1 ≈ direct.1.1 ∘ (ty_sub_comp T σ τ S)^Ext[T].
Proof.
  unfold iter, direct.
  apply (context_double_lift_hom_ext T (σ ∘ τ) A B).
  - transitivity (context_proj T S[σ]Ty[T][τ]Ty[T]).
    + transitivity ((context_proj T A[σ]Ty[T][τ]Ty[T] ∘
        context_proj T B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T]) ∘ iter.1.1).
      * rewrite <- comp_assoc. apply comp_r. exact Kbase.
      * exact (fst (sigma_reindex_square T τ (sigma_type_sub T σ HS))).
    + symmetry. rewrite <- comp_assoc.
      transitivity (context_proj T S[σ ∘ τ]Ty[T] ∘ (ty_sub_comp T σ τ S)^Ext[T]).
      * apply comp_r. exact (fst (sigma_reindex_square T (σ ∘ τ) HS)).
      * apply context_conv_proj.
  - transitivity (HS.1.1 ∘ ((σ ∘ τ)^+[T, S] ∘ (ty_sub_comp T σ τ S)^Ext[T])).
    + rewrite <- comp_assoc, Kupper, comp_assoc,
        (snd (sigma_reindex_square T τ (sigma_type_sub T σ HS))),
        <- comp_assoc, (snd (sigma_reindex_square T σ HS)), comp_assoc, context_lift_comp.
      reflexivity.
    + symmetry. rewrite <- comp_assoc.
      transitivity ((HS.1.1 ∘ (σ ∘ τ)^+[T, S]) ∘ (ty_sub_comp T σ τ S)^Ext[T]).
      * apply comp_r. exact (snd (sigma_reindex_square T (σ ∘ τ) HS)).
      * apply comp_assoc.
Qed.

(** Every boundary with these two equations is the selected comparison,
    by cancelling the iterated candidate, not by comparing proof fields. *)

(** 满足这两个方程的任意边界都等于选定比较；通过消去迭代候选而非比较证明字段。 *)

Theorem sigma_composition_unique : k ≈ sigma_composition_iso.1.
Proof.
  apply (iso_cancel_r iter.1).
  transitivity (direct.1.1 ∘ (ty_sub_comp T σ τ S)^Ext[T]).
  - exact sigma_composition_square.
  - change (direct.1.1 ∘ (ty_sub_comp T σ τ S)^Ext[T] ≈
      ((direct.1.1 ∘ (ty_sub_comp T σ τ S)^Ext[T]) ∘ iter.1.2.1) ∘ iter.1.1).
    rewrite comp_assoc, (fst iter.1.2.2), comp_id_r. reflexivity.
Qed.

(** Inverting the comparison square retains the original selected inverses. *)

(** 反转比较方形保留原选定逆。 *)

Definition sigma_composition_inverse_square
  : direct.1.2.1 ∘ k ≈ (ty_sub_comp T σ τ S)^Ext[T] ∘ iter.1.2.1
  := iso_square_inv iter.1 direct.1 (ty_sub_comp T σ τ S)^Ext[T] k
      (symmetry sigma_composition_square).

(** Universal pairs commute with the supplied boundary and the result-type
    composition conversion, without another pairing universal property. *)

(** 泛配对与给定边界及结果类型复合转换交换，无需另一配对泛性质。 *)

Theorem sigma_composition_pair {Ξ : C}
    (h : Hom Ξ (Θ ▹[T] A[σ]Ty[T][τ]Ty[T]))
    (b : Tm T Ξ B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T][h]Ty[T])
  : direct.1.2.1 ∘ (k ∘ ⟨h; b⟩[T, B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T]])
      ≈ (ty_sub_comp T σ τ S)^Ext[T] ∘ sigma_pair_arrow T iter h b.
Proof.
  rewrite <- comp_assoc, sigma_composition_inverse_square, comp_assoc. reflexivity.
Qed.

End SigmaComposition.

(** The double comparison is independent of the supplied sum presentation in
    Hom equality, although its stored maps and witnesses may differ natively. *)

(** 双重比较在 Hom 相等下不依赖给定和呈现，尽管所存映射及见证可以原生不同。 *)

Theorem sigma_composition_candidate_independent {C : Cat}
    (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
    {Γ Δ Θ : C} (σ : Hom Δ Γ) (τ : Hom Θ Δ)
    {A S R : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : (sigma_composition_iso T σ τ HS).1 ≈ (sigma_composition_iso T σ τ HR).1.
Proof.
  symmetry. exact (sigma_composition_unique T σ τ HS
    (sigma_composition_iso T σ τ HR).1
    (sigma_composition_base T σ τ HR) (sigma_composition_upper T σ τ HR)).
Qed.
