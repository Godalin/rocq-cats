From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Isomorphism
  DTT.Sigma
  DTT.SigmaComparison
  DTT.SigmaElimination.

(** * Dependent Elimination across Candidate Comparisons

    Fix two candidates for the same dependent pair. Their context comparison
    transports motives; general recovery naturality compares the resulting
    eliminations without identifying the chosen codes or equality witnesses. *)

(** * 候选比较上的依赖消去

    固定同一依赖对的两个候选，由上下文比较运输动机，再由一般恢复自然性比较
    消去结果，不识别选定代码或相等见证。 *)

Section SigmaEliminationComparison.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ : C} {A S R : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B).
Let k := (sigma_context_iso T HR HS).1.

(** The inverse-presentation equation supplies the motive boundary. *)

(** 逆呈现方程提供动机边界。 *)

Definition sigma_elim_compare_boundary (P : Ty T (Γ ▹[T] S))
  : P[k]Ty[T][HR.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T]
  := transitivity (ty_sub_comp T k HR.1.2.1 P)
      (ty_sub_equiv T (sigma_context_inverse T HS HR) P).

(** The transported branch is the original branch converted along the
    supplied boundary, with no extra identity-substitution wrapper. *)

(** 运输后的分支为沿给定边界转换的原分支，不附加恒等替换包装。 *)

Definition sigma_elim_compare_branch_resp (P : Ty T (Γ ▹[T] S))
    (e : P[k]Ty[T][HR.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T])
  : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T] →r
      Tm T (Γ ▹[T] A ▹[T] B) P[k]Ty[T][HR.1.2.1]Ty[T]
  := tm_conv T (symmetry e).

(** The branch action is independent of which boundary witness is supplied. *)

(** 分支作用不依赖所给边界见证的选择。 *)

Theorem sigma_elim_compare_branch_boundary (P : Ty T (Γ ▹[T] S))
    (e e' : P[k]Ty[T][HR.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T])
  : sigma_elim_compare_branch_resp P e ≈f sigma_elim_compare_branch_resp P e'.
Proof. intros b. apply tm_conv_witness_independent. Qed.

(** Changing candidate commutes with dependent elimination. The supplied
    boundary need only have the stated endpoints, not equal the helper. *)

(** 更换候选与依赖消去交换；给定边界只需具有所述端点，无需等于辅助构造。 *)

Theorem sigma_elim_compare (P : Ty T (Γ ▹[T] S))
    (e : P[k]Ty[T][HR.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T])
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
  : (sigma_elim_resp T HS P b)[k]Tm[T] ≈S
      sigma_elim_resp T HR P[k]Ty[T] (sigma_elim_compare_branch_resp P e b).
Proof.
  pose (Q := transitivity (sigma_context_inverse T HS HR)
    (symmetry (comp_id_r HS.1.2.1))).
  pose (d := transitivity e (symmetry (ty_sub_id T P[HS.1.2.1]Ty[T]))).
  transitivity (sigma_elim_resp T HR P[k]Ty[T]
    (symmetry d ▸[T] b[id]Tm[T])).
  - exact (tm_sub_retract_square T HS.1.2.1 HS.1.1 (fst HS.1.2.2) (snd HS.1.2.2)
      HR.1.2.1 HR.1.1 (fst HR.1.2.2) (snd HR.1.2.2) k id Q P d b).
  - apply (func_proper (sigma_elim_resp T HR P[k]Ty[T])).
    transitivity (symmetry e ▸[T] (ty_sub_id T P[HS.1.2.1]Ty[T] ▸[T] b[id]Tm[T])).
    + apply tm_conv_comp.
    + apply func_proper. apply tm_sub_id.
Qed.

End SigmaEliminationComparison.
