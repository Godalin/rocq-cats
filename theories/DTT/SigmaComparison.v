From Cats Require Import
  Cat.Core Cat.Functor.Core
  Instance.Set.Core Instance.Set.Fam.Core Instance.Set.Fam.Cat
  DTT.CwF DTT.Context.Section DTT.Sigma.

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
  apply (@func_proper _ _ (sigma_join_resp T HQ)).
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
  apply (@func_proper _ _ (sigma_join_resp T HR)). apply sigma_β.
Qed.

(** The native first terms agree; no equality of their section witnesses is needed. *)

(** 原生首项相等，无需截面见证相等。 *)

Theorem sigma_compare_fst {S R : Ty T Γ}
    (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B) (t : Tm T Γ S)
  : sigma_fst T HR (sigma_compare_resp HS HR t) ≈S sigma_fst T HS t.
Proof.
  apply (@func_proper _ _ (section_to_term_resp T A)).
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

End SigmaComparison.
