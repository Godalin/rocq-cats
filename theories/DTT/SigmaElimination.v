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
  DTT.Sigma.

(** * Dependent Elimination for Fixed Sum Candidates

    Fix chosen extensions and a supplied comparison with the double extension.
    A motive over the sum context is recovered from its restriction to that
    double extension. All transports use the given inverse equations. *)

(** * 固定和候选的依赖消去

    固定选定扩张及与双重扩张的给定比较。和上下文上的动机由其在双重扩张上的
    限制恢复，所有运输使用给定的互逆方程。 *)

Section SigmaElimination.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T} {Γ : C} {A S : Ty T Γ}
  {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type T A S B).

(** The branch is indexed along the specified inverse comparison. *)

(** 分支沿指定逆比较索引。 *)

Definition sigma_elim_resp (P : Ty T (Γ ▹[T] S))
  : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T] →r Tm T (Γ ▹[T] S) P
  := tm_sub_retract_resp T HS.1.2.1 HS.1.1 (fst HS.1.2.2) P.

(** Restriction of elimination recovers the branch by designated equality. *)

(** 消去的限制在指定相等下恢复分支。 *)

Theorem sigma_elim_β (P : Ty T (Γ ▹[T] S))
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
  : (sigma_elim_resp P b)[HS.1.2.1]Tm[T] ≈S b.
Proof.
  exact (tm_sub_retract_η T HS.1.2.1 HS.1.1
    (fst HS.1.2.2) (snd HS.1.2.2) P b).
Qed.

(** Elimination of a restricted term recovers that term. *)

(** 对限制后的项消去，恢复原项。 *)

Theorem sigma_elim_η (P : Ty T (Γ ▹[T] S)) (t : Tm T (Γ ▹[T] S) P)
  : sigma_elim_resp P t[HS.1.2.1]Tm[T] ≈S t.
Proof. apply tm_sub_retract_β. Qed.

(** The branch determines the extension uniquely, without proof-field equality. *)

(** 分支唯一确定扩张，无需证明字段相等。 *)

Theorem sigma_elim_unique (P : Ty T (Γ ▹[T] S))
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
    (t : Tm T (Γ ▹[T] S) P) (H : t[HS.1.2.1]Tm[T] ≈S b)
  : t ≈S sigma_elim_resp P b.
Proof.
  apply (tm_sub_inj T HS.1.2.1 HS.1.1 (fst HS.1.2.2) P).
  transitivity b; [exact H |symmetry; apply sigma_elim_β].
Qed.

(** Evaluation on any supplied argument substitutes the recovered term. *)

(** 在任意给定参数上求值，即替换恢复后的项。 *)

Definition sigma_elim_at {Δ : C} (P : Ty T (Γ ▹[T] S))
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
    (k : Hom Δ (Γ ▹[T] S))
  : Tm T Δ P[k]Ty[T] := (sigma_elim_resp P b)[k]Tm[T].

(** Evaluation on the universal pair agrees with the substituted branch,
    after the original composition conversion. *)

(** 泛配对上的求值在原复合转换后与替换后的分支相符。 *)

Theorem sigma_elim_pair_β {Δ : C} (P : Ty T (Γ ▹[T] S))
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
    (h : Hom Δ (Γ ▹[T] A)) (v : Tm T Δ B[h]Ty[T])
  : sigma_elim_at P b (sigma_pair_arrow T HS h v) ≈S
      ty_sub_comp T HS.1.2.1 ⟨h; v⟩[T, B] P ▸[T] b[⟨h; v⟩[T, B]]Tm[T].
Proof.
  transitivity (ty_sub_comp T HS.1.2.1 ⟨h; v⟩[T, B] P ▸[T]
    ((sigma_elim_resp P b)[HS.1.2.1]Tm[T])[⟨h; v⟩[T, B]]Tm[T]).
  - symmetry. apply tm_sub_comp.
  - apply func_proper. apply func_proper. apply sigma_elim_β.
Qed.

End SigmaElimination.
