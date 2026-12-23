From Cats Require Import
  Cat.Core
  Cat.Section
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Section
  DTT.Sigma.

(** * Comparing Fixed Sum Candidates

    Fix chosen extensions and two candidates for the same dependent pair.
    Their common double extension compares terms without identifying type
    codes, context objects or inverse witnesses. *)

(** * 比较固定和候选

    固定选定扩张及同一依赖对的两个候选。其共同双重扩张给出项比较，
    不识别类型代码、上下文对象或逆见证。 *)

Section SigmaComparison.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T} {Γ : C} {A : Ty T Γ}
  {B : Ty T (Γ ▹[T] A)}.

(** Split with the source candidate and join with the target candidate. *)

(** 用源候选分解，再用目标候选合并。 *)

Definition sigma_compare_resp {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : Tm T Γ S →r Tm T Γ R
  := sigma_join_resp T HR ∘r sigma_split_resp T HS.

(** Comparison preserves the complete dependent coordinates. *)

(** 比较保持完整依赖坐标。 *)

Theorem sigma_compare_split {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B) (t : Tm T Γ S)
  : sigma_split_resp T HR (sigma_compare_resp HS HR t) ≈S sigma_split_resp T HS t.
Proof. exact (sigma_β T HR (sigma_split_resp T HS t)). Qed.

(** A comparison to the same candidate is the identity in term equality. *)

(** 到同一候选的比较在项相等下为恒等。 *)

Theorem sigma_compare_id {S : Ty T Γ} (HS : is_sigma_type T A S B) (t : Tm T Γ S)
  : sigma_compare_resp HS HS t ≈S t.
Proof. exact (sigma_η T HS t). Qed.

(** Successive comparisons agree with the direct comparison. *)

(** 连续比较与直接比较相符。 *)

Theorem sigma_compare_comp {S R Q : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
    (HQ : is_sigma_type T A Q B) (t : Tm T Γ S)
  : sigma_compare_resp HR HQ (sigma_compare_resp HS HR t) ≈S sigma_compare_resp HS HQ t.
Proof.
  apply (func_proper (sigma_join_resp T HQ)).
  apply sigma_compare_split.
Qed.

(** Reversing the two supplied candidates gives a two-sided inverse. *)

(** 交换两个给定候选给出双侧逆。 *)

Theorem sigma_compare_inv {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B) (t : Tm T Γ S)
  : sigma_compare_resp HR HS (sigma_compare_resp HS HR t) ≈S t.
Proof.
  transitivity (sigma_compare_resp HS HS t).
  - apply sigma_compare_comp.
  - apply sigma_compare_id.
Qed.

(** Pairing commutes with comparison, retaining the same first-term section. *)

(** 配对与比较交换，保留同一首项截面。 *)

Theorem sigma_compare_pair {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
    (a : Tm T Γ A) (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T])
  : sigma_compare_resp HS HR (sigma_pair T HS a b) ≈S sigma_pair T HR a b.
Proof.
  apply (func_proper (sigma_join_resp T HR)). apply sigma_β.
Qed.

(** The native first terms agree; no equality of their section witnesses is needed. *)

(** 原生首项相等，无需截面见证相等。 *)

Theorem sigma_compare_fst {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B) (t : Tm T Γ S)
  : sigma_fst T HR (sigma_compare_resp HS HR t) ≈S sigma_fst T HS t.
Proof.
  apply (func_proper (section_to_term_resp T A)).
  apply comp_l. exact (sigma_compare_split HS HR t).
Qed.

(** Explicit common carrier/equality bounds package the mutually inverse maps;
    native source and target equality levels are not identified. *)

(** 显式共同载体／相等上界打包互逆映射，不识别原生源与目标相等层级。 *)

Definition sigma_compare_iso@{v q +} {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : LiftS@{_ _ v q} (Tm T Γ S) ≅[SetCat] LiftS@{_ _ v q} (Tm T Γ R).
Proof.
  exists ((sigma_compare_resp HS HR)^↑S), ((sigma_compare_resp HR HS)^↑S). split;
    intros [t]; constructor; apply sigma_compare_inv.
Defined.

(** The common double extension compares the contexts over the same base.
    Its specified inverse is the reverse comparison, not a fresh choice. *)

(** 共同双重扩张在同一基底上比较上下文，指定逆为反向比较，并非重新选择。 *)

Definition sigma_context_iso {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : (Γ ▹[T] S) ≅ (Γ ▹[T] R)
  := iso_trans HS.1 (iso_symm HR.1).

(** The comparison commutes with projection to the original base. *)

(** 比较与到原基底的投影交换。 *)

Theorem sigma_context_base {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : context_proj T R ∘ (sigma_context_iso HS HR).1 ≈ context_proj T S.
Proof.
  change (context_proj T R ∘ (HR.1.2.1 ∘ HS.1.1) ≈ context_proj T S).
  rewrite <- comp_assoc, sigma_inverse_base. exact HS.2.
Qed.

(** Both context presentations retain the same double-extension coordinates. *)

(** 两种上下文呈现保留相同的双重扩张坐标。 *)

Theorem sigma_context_coordinates {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : HR.1.1 ∘ (sigma_context_iso HS HR).1 ≈ HS.1.1.
Proof.
  change (HR.1.1 ∘ (HR.1.2.1 ∘ HS.1.1) ≈ HS.1.1).
  rewrite <- comp_assoc, (snd HR.1.2.2), comp_id_l. reflexivity.
Qed.

(** Comparing back commutes with the supplied inverse presentation. *)

(** 反向比较与给定逆呈现交换。 *)

Theorem sigma_context_inverse {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
  : (sigma_context_iso HR HS).1 ∘ HR.1.2.1 ≈ HS.1.2.1.
Proof.
  change ((HS.1.2.1 ∘ HR.1.1) ∘ HR.1.2.1 ≈ HS.1.2.1).
  rewrite comp_assoc, (snd HR.1.2.2), comp_id_r. reflexivity.
Qed.

(** The context comparison is an identity for the same candidate. *)

(** 同一候选的上下文比较为恒等。 *)

Theorem sigma_context_id {S : Ty T Γ} (HS : is_sigma_type T A S B)
  : (sigma_context_iso HS HS).1 ≈ id.
Proof. exact (fst HS.1.2.2). Qed.

(** Comparisons compose coherently in specified Hom equality. *)

(** 比较的复合在指定 Hom 相等下相干。 *)

Theorem sigma_context_comp {S R Q : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
    (HQ : is_sigma_type T A Q B)
  : (sigma_context_iso HR HQ).1 ∘ (sigma_context_iso HS HR).1
      ≈ (sigma_context_iso HS HQ).1.
Proof.
  change ((HQ.1.2.1 ∘ HR.1.1) ∘ (HR.1.2.1 ∘ HS.1.1)
    ≈ HQ.1.2.1 ∘ HS.1.1).
  rewrite comp_assoc, <- (comp_assoc HR.1.1), (snd HR.1.2.2), comp_id_l.
  reflexivity.
Qed.

(** Universal pairing retains both supplied coordinates under comparison. *)

(** 泛配对在比较下保留两个给定坐标。 *)

Theorem sigma_context_pair {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B)
    {Θ : C} (h : Hom Θ (Γ ▹[T] A)) (b : Tm T Θ B[h]Ty[T])
  : (sigma_context_iso HS HR).1 ∘ sigma_pair_arrow T HS h b
      ≈ sigma_pair_arrow T HR h b.
Proof.
  change ((HR.1.2.1 ∘ HS.1.1) ∘ (HS.1.2.1 ∘ ⟨h; b⟩[T, B])
    ≈ HR.1.2.1 ∘ ⟨h; b⟩[T, B]).
  rewrite comp_assoc, <- (comp_assoc HS.1.1), (snd HS.1.2.2), comp_id_l.
  reflexivity.
Qed.

(** The existing term comparison is precisely the induced section map,
    up to the original term-section eta equation. *)

(** 已有项比较恰为诱导截面映射，比较使用原项—截面的 eta 方程。 *)

Theorem sigma_context_term {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B) (t : Tm T Γ S)
  : ((sigma_compare_resp HS HR t)^Sec[T, R]).1
      ≈ (sigma_context_iso HS HR).1 ∘ (t^Sec[T, S]).1.
Proof.
  transitivity (HR.1.2.1 ∘ (HS.1.1 ∘ (t^Sec[T, S]).1)).
  - exact (term_section_η T R
      (section_of_map_resp HR.1.2.1 (sigma_inverse_base T HR) (sigma_split_resp T HS t))).
  - symmetry. apply comp_assoc.
Qed.

End SigmaComparison.
