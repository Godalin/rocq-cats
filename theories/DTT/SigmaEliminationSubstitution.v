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
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaElimination
  DTT.SigmaSubstitution.

(** * Reindexing Dependent Sum Elimination

    Fix a candidate and a substitution. The accepted inverse comparison
    square transports branches; general term recovery supplies naturality.
    No equality of motive-boundary witnesses or stable sum choice is needed. *)

(** * 重索引依赖和消去

    固定候选及替换，由已接收的逆比较方形运输分支，再由一般项恢复给出自然性。
    无需动机边界见证相等或稳定和选择。 *)

Section SigmaEliminationSubstitution.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ : C} (σ : Hom Δ Γ) {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B).
Let HK := sigma_type_sub T σ HS.
Let k := σ^+[T, S].
Let l := (σ^+[T, A])^+[T, B].

(** The square provides a motive comparison through the two original
    composition boundaries. Any comparison with these endpoints is admissible. *)

(** 方形通过两个原复合边界提供动机比较；具有这些端点的任意比较均可使用。 *)

Definition sigma_elim_sub_boundary (P : Ty T (Γ ▹[T] S))
  : P[k]Ty[T][HK.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T][l]Ty[T]
  := transitivity (ty_sub_comp T k HK.1.2.1 P)
      (transitivity (ty_sub_equiv T (sigma_reindex_inverse_square T σ HS) P)
        (symmetry (ty_sub_comp T HS.1.2.1 l P))).

(** Substitute a branch and convert along the caller's boundary. Both maps
    are the existing respectful operations; no extra Proper field is needed. *)

(** 替换分支并沿调用者的边界转换。两个映射均为已有保相等运算，无需额外 Proper 字段。 *)

Definition sigma_elim_branch_sub_resp (P : Ty T (Γ ▹[T] S))
    (e : P[k]Ty[T][HK.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T][l]Ty[T])
  : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T] →r
      Tm T (Δ ▹[T] A[σ]Ty[T] ▹[T] B[σ^+[T, A]]Ty[T]) P[k]Ty[T][HK.1.2.1]Ty[T]
  := tm_conv T (symmetry e) ∘r tm_sub T l.

(** Different boundary witnesses give equivalent branches, not equal witnesses. *)

(** 不同边界见证给出等价分支，并非相等见证。 *)

Theorem sigma_elim_branch_sub_boundary (P : Ty T (Γ ▹[T] S))
    (e e' : P[k]Ty[T][HK.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T][l]Ty[T])
  : sigma_elim_branch_sub_resp P e ≈f sigma_elim_branch_sub_resp P e'.
Proof. intros b. apply tm_conv_witness_independent. Qed.

(** Reindexing elimination agrees with eliminating the transported branch.
    The branch is not required to be the restriction of a supplied term. *)

(** 重索引消去与消去运输后的分支相符；不要求分支为某给定项的限制。 *)

Theorem sigma_elim_sub (P : Ty T (Γ ▹[T] S))
    (e : P[k]Ty[T][HK.1.2.1]Ty[T] ≈S P[HS.1.2.1]Ty[T][l]Ty[T])
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
  : (sigma_elim_resp T HS P b)[k]Tm[T] ≈S
      sigma_elim_resp T HK P[k]Ty[T] (sigma_elim_branch_sub_resp P e b).
Proof.
  exact (tm_sub_retract_square T HS.1.2.1 HS.1.1 (fst HS.1.2.2) (snd HS.1.2.2)
    HK.1.2.1 HK.1.1 (fst HK.1.2.2) (snd HK.1.2.2) k l
    (sigma_reindex_inverse_square T σ HS) P e b).
Qed.

End SigmaEliminationSubstitution.
