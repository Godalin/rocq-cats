From Cats.Logic.CPC Require Export Boolean.
From Cats.Logic.IPC Require Export Subformula.
From Cats.Data.Bool Require Import Order.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** * Truth Tables with Proofs

    Each row supplies a literal for each relevant atom. IPC
    alone derives the corresponding sign of every subformula.
    Classical reasoning enters only when merging two rows. *)

(** * 带证明的真值表

    每一行给出相关原子的正负文字。仅用 IPC 就能推导每个子式
    对应的正负判断。只有合并两行时才需要经典推理。 *)

Section Signs.
Context {V : Type} {Δ : list (Formula V)}.

Definition signed (A : Formula V) (b : bool)
  := if b then A else ¬ᵢ A.

Context {A B : Formula V} {a b : bool}
  (p : Δ ⊢ᵢ signed A a) (q : Δ ⊢ᵢ signed B b).

Definition signed_and
  : Δ ⊢ᵢ signed (A ∧ᵢ B) (andb a b).
Proof.
  destruct a.
  - destruct b.
    + exact (and_i p q).
    + exact (imp_i (imp_e (weaken q) (and_r newest))).
  - exact (imp_i (imp_e (weaken p) (and_l newest))).
Defined.

Definition signed_or
  : Δ ⊢ᵢ signed (A ∨ᵢ B) (orb a b).
Proof.
  destruct a.
  - exact (or_l p).
  - destruct b.
    + exact (or_r q).
    + apply imp_i. refine (or_e newest _ _).
      * exact (imp_e (weaken (weaken p)) newest).
      * exact (imp_e (weaken (weaken q)) newest).
Defined.

Definition signed_imp
  : Δ ⊢ᵢ signed (A ⇒ᵢ B) (orb (negb a) b).
Proof.
  destruct a.
  - destruct b.
    + exact (imp_i (weaken q)).
    + exact (imp_i (imp_e (weaken q) (imp_e newest (weaken p)))).
  - exact (imp_i (false_e (imp_e (weaken p) newest))).
Defined.

End Signs.

(** ** Evaluating One Row

    The subformula closure restricts the row to the atoms in
    the sequent. A false premise closes the branch immediately. *)

(** ** 求值一行

    子式闭包将真值表的列限制为相继式中出现的原子。
    前提为假时直接关闭该分支。 *)

Section Row.
Context {V : Type} {Δ : list (Formula V)} {v : V → bool}
  {L : list (Formula V)}
  (closed : subformula_closed L)
  (row : ∀ p, Hyp L (atom p) → (Δ ⊢ᵢ signed (atom p) (v p))).

Definition truth_deriv (A : Formula V)
  : Hyp L A → (Δ ⊢ᵢ signed A (truth_value v A)).
Proof.
  induction A as [p| | |A a B b|A a B b|A a B b]; intro i.
  - exact (row p i).
  - exact truth_i.
  - exact (imp_i newest).
  - destruct (closed _ i) as [j k]. exact (signed_and (a j) (b k)).
  - destruct (closed _ i) as [j k]. exact (signed_or (a j) (b k)).
  - destruct (closed _ i) as [j k]. exact (signed_imp (a j) (b k)).
Defined.

Definition check_premises (Γ : list (Formula V))
  : context_incl Γ L → context_incl Γ Δ →
    models_all (TruthSemantics V) v Γ ∨ (Δ ⊢ᵢ ⊥ᵢ).
Proof.
  induction Γ as [|A Γ ih]; intros inc j.
  - left. intros B [].
  - pose proof (truth_deriv A (inc _ (inl here))) as a.
    destruct (truth_value v A) eqn:e.
    + destruct (ih (λ _ i, inc _ (inr i)) (λ _ i, j _ (inr i)))
        as [t|p].
      * left. intros B [k|i].
        -- destruct k. change (bool_le true (truth_value v A)).
           rewrite e. exact tt.
        -- exact (t B i).
      * right. exact p.
    + right. exact (imp_e a (hyp (j _ (inl here)))).
Defined.

End Row.

Fixpoint atom_labels {V : Type} (L : list (Formula V))
  : list V
  := match L with
     | nil => nil
     | atom p :: T => p :: atom_labels T
     | _ :: T => atom_labels T
     end.

Definition atom_label_in {V : Type} (L : list (Formula V)) (p : V)
  : Hyp L (atom p) → Hyp (atom_labels L) p.
Proof.
  induction L as [|B L ih]; intro i.
  - destruct i.
  - destruct i as [e|i].
    + inversion e. left. exact here.
    + destruct B; try exact (ih i). right. exact (ih i).
Defined.

(** ** Splitting on Atoms

    The remaining labels and the literals in [Δ] together cover
    every atom. Split only on the last occurrence of each label.
    All countervaluations refer to the original premises [Γ]. *)

(** ** 按原子分类讨论

    尚待处理的标签和 [Δ] 中的文字一起覆盖全部原子。
    每个标签只在最后一次出现时分支。所有反赋值针对原始前提 [Γ]。 *)

Section Search.
Context {V : Type} (d : ∀ p q : V, Decision (p = q))
  (Γ : list (Formula V)) (A : Formula V).

Let L := subformula_closure (A :: Γ).
Let closed
  : subformula_closed L
  := subformula_closure_closed (A :: Γ).
Let inc
  : context_incl (A :: Γ) L
  := subformula_incl (A :: Γ).
Let refutation
  := ∃ v, is_countermodel (TruthSemantics V) v Γ A.

Definition truth_rows (R : list V)
  : ∀ Δ (v : V → bool), context_incl Γ Δ →
    (∀ p, Hyp L (atom p) →
      Hyp R p ∨ (Δ ⊢ᵢ signed (atom p) (v p))) →
    (Δ ⊢ᶜ A) ∨ refutation.
Proof.
  induction R as [|p R ih]; intros Δ v j h.
  - assert (row : ∀ p, Hyp L (atom p) →
        (Δ ⊢ᵢ signed (atom p) (v p))).
    { intros p i. destruct (h p i) as [[]|a]. exact a. }
    destruct (check_premises closed row Γ
      (λ _ i, inc _ (inr i)) j) as [t|bad].
    + pose proof (truth_deriv closed row A (inc _ (inl here))) as a.
      destruct (truth_value v A) eqn:e.
      * left. exact (ipc_incl a).
      * right. exists v. split; [exact t|].
        change (¬ bool_le true (truth_value v A)).
        rewrite e. intros [].
    + left. exact (false_e (ipc_incl bad)).
  - destruct (hyp_decision d R p) as [k|_].
    { apply (ih Δ v j). intros q i.
      destruct (h q i) as [[e|r]|a].
      - destruct e. left. exact k.
      - left. exact r.
      - right. exact a. }
    pose (update := λ (b : bool) (q : V),
      match d p q with inl _ => b | inr _ => v q end).
    assert (step : ∀ b : bool,
      (signed (atom p) b :: Δ ⊢ᶜ A) ∨ refutation).
    { intro b. refine (ih (signed (atom p) b :: Δ) (update b)
        (λ _ i, inr (j _ i)) _).
      intros q i. unfold update. destruct (d p q) as [e|n].
      - destruct e. right. exact newest.
      - destruct (h q i) as [[e|r]|a].
        + destruct e. destruct (n eq_refl).
        + left. exact r.
        + right. exact (weaken a). }
    destruct (step true) as [yes|c]; [|right; exact c].
    destruct (step false) as [no|c]; [|right; exact c].
    left. exact (classical_cases yes no).
Defined.

(** Start with no fixed literals. Labels outside the sequent
    keep their default value of false. *)

(** 初始时没有固定的文字。未出现的标签保持默认值假。 *)

Definition classical_proof_or_countermodel
  : (Γ ⊢ᶜ A) ∨ (∃ v, is_countermodel (TruthSemantics V) v Γ A)
  := truth_rows (atom_labels L) Γ (λ _, false) (λ _ i, i)
    (λ p i, inl (atom_label_in L p i)).

End Search.

(** Soundness turns a countervaluation into a refutation of
    derivability. Conversely, validity excludes this branch. *)

(** 由可靠性，反赋值排除可导性。反过来，有效性排除反赋值分支。 *)

Definition classical_decision {V : Type}
    (d : ∀ p q : V, Decision (p = q))
    (Γ : list (Formula V)) (A : Formula V)
  : Decision (Γ ⊢ᶜ A).
Proof.
  destruct (classical_proof_or_countermodel d Γ A) as [p|[v c]].
  - left. exact p.
  - right. exact (countermodel_refutes truth_sound c).
Defined.

Definition truth_complete {V : Type}
    (d : ∀ p q : V, Decision (p = q))
  : is_complete (TruthSemantics V) ClassicalDeriv.
Proof.
  intros Γ A h.
  destruct (classical_proof_or_countermodel d Γ A) as [p|[v [t n]]].
  - exact p.
  - destruct (n (h v t)).
Defined.
