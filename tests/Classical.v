From Cats.Logic.CPC Require Import Decision.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** Only the comparison with two values needs decisions on labels. *)

Section Comparison.
Universe a.
Constraint Set < a.
Context {V : Type@{a}} (Γ : list (Formula V)) (A : Formula V).

Example via_ipc
  : (Γ ⊢ᶜ A) ↔ (Γ ⊢ᵢ ¬ᵢ ¬ᵢ A)
  := glivenko Γ A.

Let E := ConsequencePoset (Formula V).

Example two_values (d : ∀ p q : V, Decision (p = q))
  : (consequence (BooleanSemantics V) : E)
    ≈S consequence (TruthSemantics V)
  := adequate_equiv boolean_sound boolean_complete
    truth_sound (truth_complete d).

End Comparison.

(** Inspect the actual proof branch and independently evaluate
    both the premise and the conclusion of a refuted sequent. *)

Section Search.
Let p := atom true.
Let q := atom false.

Definition atom_eq (x y : bool)
  : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Definition proved (Γ : list (Formula bool)) (A : Formula bool)
  := match classical_decision atom_eq Γ A with
     | inl _ => true
     | inr _ => false
     end.

Example peirce_law
  : proved nil (((p ⇒ᵢ q) ⇒ᵢ p) ⇒ᵢ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example excluded_middle_atom
  : proved nil (p ∨ᵢ ¬ᵢ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example double_negation
  : proved ((¬ᵢ ¬ᵢ p) :: nil) p = true.
Proof. vm_compute. reflexivity. Qed.

Example repeated_labels
  : proved ((p ∧ᵢ q) :: p :: nil) (q ∧ᵢ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example no_atoms
  : proved nil (⊤ᵢ ⇒ᵢ ⊥ᵢ) = false.
Proof. vm_compute. reflexivity. Qed.

Example converse_fails
  : match classical_proof_or_countermodel atom_eq
      ((p ⇒ᵢ q) :: nil) (q ⇒ᵢ p) with
    | inl _ => false
    | inr (v; _) =>
        andb (truth_value v (p ⇒ᵢ q))
          (negb (truth_value v (q ⇒ᵢ p)))
    end = true.
Proof. vm_compute. reflexivity. Qed.

End Search.
