From Cats.Logic.Modal Require Import Topology.
From Cats.Logic.CPC Require Import Modal.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope modal_scope.

(** Add a two-variable scheme locally. Modifying the datatype
    of derivations or the model interpreter is unnecessary. *)

Section Extension.
Let linearity := □ₘ (□ₘ m_atom O ⇒ₘ m_atom (S O)) ∨ₘ
  □ₘ (□ₘ m_atom (S O) ⇒ₘ m_atom O).
Let extended := modal_union K4 (Here linearity).

Context {V : Type} (A B : ModalFormula V).

Example substitute_both
  : nil ⊢[extended] □ₘ (□ₘ A ⇒ₘ B) ∨ₘ □ₘ (□ₘ B ⇒ₘ A)
  := m_axiom (A := linearity)
    (λ n, match n with O => A | _ => B end) (inr here).

Example retain_derivation (p : nil ⊢[K4] A)
  : nil ⊢[extended] A
  := modal_weaken (λ _ i, inl i) p.

Example extended_sound
  : is_sound (ModalSemantics extended V) (ModalDeriv extended)
  := modal_sound.

End Extension.

(** Instance search reuses both parents on the same frame. *)

Example shared_access (F : S4Frame)
  : @access (F : TFrame) _ = @access (F : K4Frame) _
  := eq_refl.

Example s4_valid (F : S4Frame)
  : IsModalFrame S4 F
  := _.

Example s5_valid (F : S5Frame)
  : IsModalFrame S5 F
  := _.

Example combined_valid (F : KripkeFrame)
    `{!IsTransFrame F} `{!IsSymFrame F}
  : IsModalFrame (modal_union K4 KB) F
  := _.

(** The box-free fragment needs no equality decision on labels. *)

Example via_k {V : Type} (Γ : list (Formula V)) (A : Formula V)
  : (Γ ⊢ᶜ A) ↔ (box_free_context Γ ⊢[K] box_free A)
  := box_free_embedding Γ A.

(** S5 has a sound interpretation but no box tableau. *)

Fail Definition unsupported
  : HasBoxTableau S5
  := _.

(** Compare the semantics at a common level above Set. *)

Section Comparison.
Universe a.
Constraint Set < a.
Context {V : Type@{a}} (d : ∀ p q : V, Decision (p = q)).
Let E := ConsequencePoset (ModalFormula V).

Example finite_and_arbitrary (s : ModalSystem) `{!HasBoxTableau s}
  : (consequence (FiniteModalSemantics s V) : E) ≈S
    consequence (ModalSemantics s V)
  := adequate_equiv finite_modal_sound (finite_modal_complete d s)
    modal_sound (modal_complete d s).

Example s4_and_interior
  : (consequence (ModalSemantics S4 V) : E) ≈S
    consequence (ModalTopSemantics V)
  := adequate_equiv modal_sound (modal_complete d S4)
    modal_top_sound (modal_top_complete d).

Example embedding_with_premises (Γ : list (Formula V))
    (A : Formula V)
  : (Γ ⊢ᵢ A) ↔ (godel_context Γ ⊢[S4] godel A)
  := godel_embedding d Γ A.

End Comparison.

(** Run the decision procedure and independently re-evaluate
    the hypotheses and conclusion at the returned world. *)

Section Search.
Let p := m_atom true.
Let q := m_atom false.

Definition atom_eq (x y : bool)
  : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Definition proved (s : ModalSystem) `{!HasBoxTableau s}
    (A : ModalFormula bool)
  := match modal_deriv_decision atom_eq s nil A with
     | inl _ => true
     | inr _ => false
     end.

Definition refuted (s : ModalSystem) `{!HasBoxTableau s}
    (Γ : list (ModalFormula bool)) (A : ModalFormula bool)
  : bool.
Proof.
  destruct (modal_proof_or_countermodel atom_eq s Γ A)
    as [p'|[[M x] _]].
  - exact false.
  - destruct (hyp_all_decision (λ B, modal_forces M B x)
      (λ B, modal_decision M B x) Γ) as [h|n].
    + destruct (modal_decision M A x); [exact false|exact true].
    + exact false.
Defined.

Example no_local_necessitation
  : refuted S4 (p :: nil) (□ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example k_lacks_reflexivity
  : refuted K ((□ₘ p) :: nil) p = true.
Proof. vm_compute. reflexivity. Qed.

Example t_reflexive
  : proved T (□ₘ p ⇒ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example t_lacks_transitivity
  : refuted T ((□ₘ p) :: nil) (□ₘ □ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example k4_lacks_reflexivity
  : refuted K4 ((□ₘ p) :: nil) p = true.
Proof. vm_compute. reflexivity. Qed.

Example k4_transitive
  : proved K4 (□ₘ p ⇒ₘ □ₘ □ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example reordered_extension
  : proved (modal_union K4 (modal_union K T))
      (□ₘ p ⇒ₘ □ₘ □ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example s4_transitive
  : proved S4 (□ₘ p ⇒ₘ □ₘ □ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example modal_excluded_middle
  : proved K (p ∨ₘ ¬ₘ p) = true.
Proof. vm_compute. reflexivity. Qed.

Example boxed_application
  : proved K (□ₘ (p ⇒ₘ q) ⇒ₘ □ₘ p ⇒ₘ □ₘ q) = true.
Proof. vm_compute. reflexivity. Qed.

Example translated_excluded_middle
  : refuted S4 nil (godel (atom true ∨ᵢ ¬ᵢ atom true)) = true.
Proof. vm_compute. reflexivity. Qed.

End Search.
