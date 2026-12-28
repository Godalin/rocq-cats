From Cats.Logic Require Export Context.
From Cats.Logic.IPC Require Export Deduction.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** * Closure under Immediate Constituents

    Enumerate the syntax tree in preorder. The whole context
    and the conclusion contribute to one shared list. *)

(** * 对直接子式封闭

    按前序遍历语法树，将所有前提和结论的子式收集到同一个列表。 *)

Section Subformulas.
Context {V : Type}.

Definition formula_decision (d : ∀ p q : V, Decision (p = q))
    (A B : Formula V)
  : Decision (A = B).
Proof.
  apply decision_of_sumbool. decide equality.
  apply decision_to_sumbool, d.
Defined.

Fixpoint subformulas (A : Formula V)
  : list (Formula V)
  := A :: match A with
          | B ∧ᵢ C | B ∨ᵢ C | B ⇒ᵢ C =>
              subformulas B ++ subformulas C
          | _ => nil
          end.

Fixpoint subformula_closure (Γ : list (Formula V))
  : list (Formula V)
  := match Γ with
     | nil => nil
     | A :: Δ => subformulas A ++ subformula_closure Δ
     end.

Definition constituents (L : list (Formula V)) (A : Formula V)
  : Type
  := match A with
     | B ∧ᵢ C | B ∨ᵢ C | B ⇒ᵢ C => Hyp L B ∧ Hyp L C
     | _ => unit
     end.

Definition subformula_closed (L : list (Formula V))
  := ∀ A, Hyp L A → constituents L A.

Definition subformula_self (A : Formula V)
  : Hyp (subformulas A) A.
Proof. destruct A; left; exact here. Defined.

Definition subformula_incl (Γ : list (Formula V))
  : context_incl Γ (subformula_closure Γ).
Proof.
  induction Γ as [|A Γ ih]; intros B i.
  - destruct i.
  - destruct i as [e|i].
    + destruct e. exact (hyp_left _ _ _ (subformula_self A)).
    + exact (hyp_right _ _ _ (ih B i)).
Defined.

Definition subformulas_closed (L : list (Formula V))
    (A : Formula V)
  : context_incl (subformulas A) L →
    ∀ B, Hyp (subformulas A) B → constituents L B.
Proof.
  induction A as [p| | |A a B b|A a B b|A a B b];
    intros h C [e|i].
  all: try solve [destruct e; exact tt | destruct i].
  all: try solve [destruct e; split; apply h; right;
    [apply hyp_left|apply hyp_right]; apply subformula_self].
  all: destruct (hyp_split _ _ C i) as [j|j];
    [refine (a _ C j)|refine (b _ C j)];
    intros D k; apply h; right; [apply hyp_left|apply hyp_right];
    exact k.
Defined.

Definition subformula_closure_closed (Γ : list (Formula V))
  : subformula_closed (subformula_closure Γ).
Proof.
  pose (L := subformula_closure Γ).
  assert (aux : ∀ Δ, context_incl (subformula_closure Δ) L →
    ∀ A, Hyp (subformula_closure Δ) A → constituents L A).
  { induction Δ as [|B Δ ih]; intros h A i.
    - destruct i.
    - destruct (hyp_split _ _ A i) as [j|j].
      + refine (subformulas_closed _ B _ A j).
        intros C k. apply h. exact (hyp_left _ _ C k).
      + refine (ih _ A j). intros C k. apply h.
        exact (hyp_right _ _ C k). }
  exact (aux Γ (λ _ i, i)).
Defined.

End Subformulas.
