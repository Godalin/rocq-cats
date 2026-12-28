From Cats.Logic.IPC Require Export Deduction.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** * Classical Propositional Calculus

    IPC and CPC have the same formulas and introduction and
    elimination rules. Only the turnstile changes. Excluded
    middle is an axiom of the object language at every formula. *)

(** * 经典命题演算

    IPC 与 CPC 共用公式、引入规则和消去规则，用不同的可导
    记号区分。排中律是对每个公式都可用的对象语言公理。 *)

Inductive ClassicalAxiom {V : Type} : Formula V → Type :=
  | em (A : Formula V) : ClassicalAxiom (A ∨ᵢ ¬ᵢ A).

Arguments em {_} _.

Definition ClassicalDeriv {V : Type}
  := @ND V ClassicalAxiom.

Infix "⊢ᶜ"
  := ClassicalDeriv
  (at level 99, no associativity)
  : ipc_scope.

Notation "'⊢ᶜ' A"
  := (ClassicalDeriv nil A)
  (at level 99, A at next level)
  : ipc_scope.

(** ** Classical Rules

    A classical case split eliminates a disjunction. In
    particular, double negation rules out the negative branch. *)

(** ** 经典推理规则

    经典分类讨论是对排中律的析取消去。
    特别地，双重否定排除了否定分支。 *)

Section Rules.
Context {V : Type} {Γ : list (Formula V)}.

Definition excluded_middle (A : Formula V)
  : Γ ⊢ᶜ A ∨ᵢ ¬ᵢ A
  := extra (em A).

Definition classical_cases {A B : Formula V}
    (p : A :: Γ ⊢ᶜ B) (q : (¬ᵢ A) :: Γ ⊢ᶜ B)
  : Γ ⊢ᶜ B
  := or_e (excluded_middle A) p q.

Definition double_neg_elim {A : Formula V} (p : Γ ⊢ᶜ ¬ᵢ ¬ᵢ A)
  : Γ ⊢ᶜ A
  := classical_cases newest (false_e (imp_e (weaken p) newest)).

Definition by_contradiction {A : Formula V}
    (p : (¬ᵢ A) :: Γ ⊢ᶜ ⊥ᵢ)
  : Γ ⊢ᶜ A
  := double_neg_elim (imp_i p).

End Rules.

(** Peirce's law follows by contradiction. *)

(** 使用反证法推出皮尔士律。 *)

Definition peirce {V : Type} {Γ : list (Formula V)}
    (A B : Formula V)
  : Γ ⊢ᶜ ((A ⇒ᵢ B) ⇒ᵢ A) ⇒ᵢ A.
Proof.
  apply imp_i, by_contradiction.
  refine (imp_e newest (imp_e (weaken newest) _)).
  exact (imp_i (false_e (imp_e (weaken newest) newest))).
Defined.

(** ** Glivenko's Theorem

    In IPC a doubly negated premise suffices for a doubly
    negated conclusion. The implication case also needs to
    move the double negation across a discharged hypothesis. *)

(** ** Glivenko 定理

    在 IPC 中，若结论带双重否定，前提也只需给出双重否定。
    蕴含引入还需要将双重否定移过被解除的假设。 *)

Section DoubleNegation.
Context {V : Type} {Γ : list (Formula V)}.
Context {A B : Formula V}.

Definition nn_intro (p : Γ ⊢ᵢ A)
  : Γ ⊢ᵢ ¬ᵢ ¬ᵢ A
  := imp_i (imp_e newest (weaken p)).

Definition nn_bind (p : Γ ⊢ᵢ ¬ᵢ ¬ᵢ A)
    (q : A :: Γ ⊢ᵢ ¬ᵢ ¬ᵢ B)
  : Γ ⊢ᵢ ¬ᵢ ¬ᵢ B.
Proof.
  apply imp_i. refine (imp_e (weaken p) (imp_i _)).
  exact (imp_e (imp_e (weaken (weaken (imp_i q))) newest)
    (weaken newest)).
Defined.

Definition nn_imp (p : A :: Γ ⊢ᵢ ¬ᵢ ¬ᵢ B)
  : Γ ⊢ᵢ ¬ᵢ ¬ᵢ (A ⇒ᵢ B).
Proof.
  apply imp_i.
  assert (a : (¬ᵢ (A ⇒ᵢ B)) :: Γ ⊢ᵢ ¬ᵢ ¬ᵢ A).
  { apply imp_i. refine (imp_e (weaken newest) (imp_i _)).
    exact (false_e (imp_e (weaken newest) newest)). }
  assert (b : (¬ᵢ (A ⇒ᵢ B)) :: Γ ⊢ᵢ ¬ᵢ B).
  { exact (imp_i (imp_e (weaken newest) (imp_i (weaken newest)))). }
  refine (imp_e a (imp_i _)).
  exact (imp_e (imp_e (weaken (weaken (imp_i p))) newest)
    (weaken b)).
Defined.

End DoubleNegation.

(** The translation follows the proof tree without inspecting
    atom labels. Only the extra axiom uses excluded middle
    under double negation. *)

(** 翻译递归遍历推导树，不检查原子标签。
    仅在附加公理处用到双重否定下的排中律。 *)

Definition classical_double_neg {V : Type}
    {Γ : list (Formula V)} {A} (p : Γ ⊢ᶜ A)
  : Γ ⊢ᵢ ¬ᵢ ¬ᵢ A.
Proof.
  induction p.
  - exact (nn_intro (hyp h)).
  - exact (nn_intro truth_i).
  - exact (nn_bind IHp (false_e newest)).
  - refine (nn_bind IHp1 (nn_bind (weaken IHp2) _)).
    exact (nn_intro (and_i (weaken newest) newest)).
  - exact (nn_bind IHp (nn_intro (and_l newest))).
  - exact (nn_bind IHp (nn_intro (and_r newest))).
  - exact (nn_bind IHp (nn_intro (or_l newest))).
  - exact (nn_bind IHp (nn_intro (or_r newest))).
  - refine (nn_bind IHp1 (or_e newest _ _)).
    + exact (imp_e (weaken (weaken (imp_i IHp2))) newest).
    + exact (imp_e (weaken (weaken (imp_i IHp3))) newest).
  - exact (nn_imp IHp).
  - refine (nn_bind IHp1 (nn_bind (weaken IHp2) _)).
    exact (nn_intro (imp_e (weaken newest) newest)).
  - destruct l. refine (rename _ (nn_excluded_middle _)).
    intros B [].
Defined.

(** The premises remain unchanged in both directions. *)

(** 两个方向都保持原有前提。 *)

Definition glivenko {V : Type}
    (Γ : list (Formula V)) (A : Formula V)
  : (Γ ⊢ᶜ A) ↔ (Γ ⊢ᵢ ¬ᵢ ¬ᵢ A)
  := (classical_double_neg, λ p, double_neg_elim (ipc_incl p)).
