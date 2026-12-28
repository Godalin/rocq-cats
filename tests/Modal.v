From Cats.Logic.Modal Require Import Frame.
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
