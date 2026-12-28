From Cats.Logic.IPC Require Export Deduction.
From Cats.Order Require Export Heyting.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.

(** * Heyting Semantics

    A valuation assigns an element of one Heyting algebra to
    each atom. Context extension meets the old value with the
    new assumption. Implication introduction is then precisely
    transposition along the meet adjunction. *)

(** * 海廷语义

    赋值把每个原子命题送到同一海廷代数中的一个元素。
    扩张上下文时，取原来的值和新假设的下确界。
    因此蕴含引入恰好是沿下确界伴随的转置。 *)

Section Interpretation.
Context {V : Type} {H : HeytingAlgebra} (v : V → H).

Fixpoint interpret (A : Formula V)
  : H
  := match A with
     | atom p => v p
     | ⊤ᵢ => ⊤
     | ⊥ᵢ => ⊥
     | B ∧ᵢ C => interpret B ⊓ interpret C
     | B ∨ᵢ C => interpret B ⊔ interpret C
     | B ⇒ᵢ C => interpret B ⇒ₕ interpret C
     end.

Fixpoint premises (Γ : list (Formula V))
  : H
  := match Γ with
     | nil => ⊤
     | A :: Δ => premises Δ ⊓ interpret A
     end.

Definition satisfies (Γ : list (Formula V)) (A : Formula V)
  := premises Γ ≤ interpret A.

Definition hyp_sound {Γ A} (p : Hyp Γ A)
  : satisfies Γ A.
Proof.
  unfold satisfies. induction Γ as [|B Γ ih].
  - destruct p.
  - destruct p as [e|p].
    + destruct e. apply meet_leq_r.
    + transitivity (premises Γ); [apply meet_leq_l|exact (ih p)].
Defined.

(** A proof transforms into an order witness. Case analysis
    uses distributivity derived from Heyting implication. *)

(** 将推导变成序关系的见证。分类讨论所用的分配律
    已经由海廷蕴含推出。 *)

Definition soundness_of_axioms {L : Formula V → Type}
    (laws : ∀ B, L B → ⊤ ≤ interpret B)
    {Γ A} (d : Γ ⊢ₚ[L] A)
  : satisfies Γ A.
Proof.
  unfold satisfies. induction d; cbn [premises interpret].
  - exact (hyp_sound h).
  - apply leq_top.
  - transitivity (⊥ : H); [exact IHd|apply bottom_leq].
  - apply leq_meet; assumption.
  - transitivity (interpret A ⊓ interpret B);
      [exact IHd|apply meet_leq_l].
  - transitivity (interpret A ⊓ interpret B);
      [exact IHd|apply meet_leq_r].
  - transitivity (interpret A); [exact IHd|apply leq_join_l].
  - transitivity (interpret B); [exact IHd|apply leq_join_r].
  - transitivity (premises Γ ⊓ (interpret A ⊔ interpret B)).
    + apply leq_meet; [reflexivity|exact IHd1].
    + rewrite imply_distributes. apply join_leq; assumption.
  - apply leq_imply. exact IHd.
  - transitivity ((interpret A ⇒ₕ interpret B) ⊓ interpret A).
    + apply leq_meet; assumption.
    + apply imply_eval.
  - transitivity (⊤ : H); [apply leq_top|exact (laws _ l)].
Defined.

Definition soundness {Γ A} (d : Γ ⊢ᵢ A)
  : satisfies Γ A.
Proof. refine (soundness_of_axioms _ d). intros B []. Defined.

End Interpretation.

(** Validity quantifies over algebras and atom valuations. *)

(** 有效性对海廷代数和原子赋值全称量化。 *)

Definition valid {V : Type} (Γ : list (Formula V)) (A : Formula V)
  := ∀ (H : HeytingAlgebra) (v : V → H), satisfies v Γ A.
