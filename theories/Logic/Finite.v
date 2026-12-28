From Cats.Logic Require Export Consequence.
From Cats.Set Require Export Finite Decision.

#[local]
Open Scope list_scope.
#[local]
Open Scope logic_scope.

(** * Checking Finite Families of Models

    Decide a sequent in a given family. A countermodel
    records every premise and refutes the conclusion.
    No equality test on formulas is needed. *)

(** * 检验有限模型族

    在给定的模型族中判定相继式。反模型保留每个前提的证据，
    并反驳结论。无须判定公式相等。 *)

Section Checking.
Context {F : Type} (S : Semantics F)
  (test : ∀ (A : F) (m : S), Decision (models A m)).

Definition context_decision (m : S) (Γ : list F)
  : Decision (models_all S m Γ).
Proof.
  induction Γ as [|A Γ ih].
  - left. intros B [].
  - destruct (test A m) as [p|n].
    + destruct ih as [h|k].
      * left. intros B [e|i].
        -- destruct e. exact p.
        -- exact (h B i).
      * right. exact (λ h, k (λ B i, h B (inr i))).
    + right. exact (λ h, n (h A (inl here))).
Defined.

Context `{!HasFiniteCover S}.

Definition check_consequence (Γ : list F) (A : F)
  : (Γ ⊨[S] A) ∨ (∃ m : S, is_countermodel S m Γ A).
Proof.
  refine (finite_search (X := S)
    (λ m, models_all S m Γ → models A m)
    (λ m, is_countermodel S m Γ A) _ _).
  - intros x y e p h. apply (fst (models_proper A x y e)), p.
    intros B i. exact (snd (models_proper B x y e) (h B i)).
  - intro m. destruct (context_decision m Γ) as [h|k].
    + destruct (test A m) as [p|n].
      * left. exact (λ _, p).
      * right. exact (h, n).
    + left. intro h. destruct (k h).
Defined.

End Checking.
