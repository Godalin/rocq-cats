From Cats.Logic Require Export Finite.
From Cats.Logic.IPC Require Export Kripke.
From Cats.Logic.Kripke Require Export Finite.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.
#[local]
Open Scope logic_scope.

(** * Checking a Finite Kripke Model

    Decide forcing at a given world. Implication examines all
    accessible worlds. Only accessibility and the supplied
    valuation need decisions, with no equality test on atoms
    or worlds. *)

(** * 有限克里普克模型检验

    判定在给定世界是否强迫公式。蕴含检验所有可达世界。
    只要求可达关系与给定赋值可判定，无须判定原子或世界的相等。 *)

Section ModelChecking.
Context {P : Preorder} `{!HasFiniteCover P}
  (step : ∀ x y : P, Decision (x ≤ y))
  {V : Type} (v : V → UpperSet P)
  (test : ∀ p x, Decision (v p x)).

Definition kripke_decision (A : Formula V)
  : ∀ x, Decision (kripke v A x).
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j]; intro x.
  - exact (test p x).
  - left. exact tt.
  - right. intros [].
  - destruct (i x) as [a|n].
    + destruct (j x) as [b|n].
      * left. exact (a, b).
      * right. exact (λ h, n (snd h)).
    + right. exact (λ h, n (fst h)).
  - destruct (i x) as [a|n].
    + left. left. exact a.
    + destruct (j x) as [b|m].
      * left. right. exact b.
      * right. intros [a|b]; [exact (n a)|exact (m b)].
  - refine (@box_decision (PreorderFrame P) _ step
      (λ y, kripke v A y → kripke v B y) _ _ x).
    + intros y z e. split; intros f h.
      * apply (fst (kripke_proper v B y z e)), f.
        exact (snd (kripke_proper v A y z e) h).
      * apply (snd (kripke_proper v B y z e)), f.
        exact (fst (kripke_proper v A y z e) h).
    + intro y. destruct (i y) as [a|n].
      * destruct (j y) as [b|m].
        -- left. exact (λ _, b).
        -- right. exact (λ h, m (h a)).
      * left. intro a. destruct (n a).
Defined.

(** Search for a world satisfying all premises and refuting
    the conclusion. *)

(** 搜索一个满足所有前提且反驳结论的世界。 *)

Definition kripke_sequent_check (Γ : list (Formula V))
    (A : Formula V)
  : (Γ ⊨[WorldSemantics v] A) ∨
    (∃ x, is_countermodel (WorldSemantics v) x Γ A)
  := check_consequence (WorldSemantics v) kripke_decision Γ A.

(** Check all worlds of this model. A failing world also
    refutes the existence of a closed natural deduction. *)

(** 检验此模型的所有世界。若找到失败的世界，
    就能排除该公式的无假设自然演绎推导。 *)

Definition kripke_check (A : Formula V)
  : (∀ x, kripke v A x) ∨ (∃ x, ¬ kripke v A x).
Proof.
  destruct (kripke_sequent_check nil A) as [p|[x [_ n]]].
  - left. intro x. apply (p x). intros B [].
  - right. exact (x; n).
Defined.

End ModelChecking.

(** One counterexample suffices even on an infinite frame. *)

(** 即使框架无限，一个反例也足以否定可导性。 *)

Lemma refute_deriv {P : Preorder} {V : Type}
    (v : V → UpperSet P) (A : Formula V)
    (c : ∃ x, ¬ kripke v A x)
  : ¬ (⊢ᵢ A).
Proof. intro d. exact (c.2 (kripke_sound v d c.1)). Qed.
