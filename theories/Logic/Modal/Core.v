From Cats.Logic Require Export
  Context
  Structural.

#[local]
Open Scope list_scope.

(** * Classical Propositional Modal Logic

    Implication, falsity and box are primitive. Conjunction,
    disjunction and possibility are classical abbreviations. *)

(** * 经典命题模态逻辑

    蕴含、假和必然是原始联结词。合取、析取和可能采用经典缩写。 *)

Inductive ModalFormula (V : Type) : Type :=
  | m_atom : V → ModalFormula V
  | m_false : ModalFormula V
  | m_imp : ModalFormula V → ModalFormula V → ModalFormula V
  | m_box : ModalFormula V → ModalFormula V.

Arguments m_atom {_} _.
Arguments m_false {_}.
Arguments m_imp {_} _ _.
Arguments m_box {_} _.

Declare Scope modal_scope.
Delimit Scope modal_scope with modal.
Bind Scope modal_scope with ModalFormula.

Notation "'⊥ₘ'"
  := m_false
  (at level 0)
  : modal_scope.

Infix "⇒ₘ"
  := m_imp
  (at level 90, right associativity)
  : modal_scope.

Notation "'□ₘ' A"
  := (m_box A)
  (at level 75, right associativity)
  : modal_scope.

Notation "'¬ₘ' A"
  := (m_imp A m_false)
  (at level 75, right associativity)
  : modal_scope.

#[local]
Open Scope modal_scope.

Definition m_and {V : Type} (A B : ModalFormula V)
  := ¬ₘ (A ⇒ₘ B ⇒ₘ ⊥ₘ).

Definition m_or {V : Type} (A B : ModalFormula V)
  := ¬ₘ A ⇒ₘ B.

Infix "∧ₘ"
  := m_and
  (at level 80, right associativity)
  : modal_scope.

Infix "∨ₘ"
  := m_or
  (at level 85, right associativity)
  : modal_scope.

Notation "'◇ₘ' A"
  := (¬ₘ □ₘ ¬ₘ A)
  (at level 75, right associativity)
  : modal_scope.

(** ** Axiom Schemes

    A system specifies additional schemes over numbered
    variables. Uniform substitution supplies an arbitrary
    formula for each variable, including repeated occurrences.
    The empty family gives normal modal logic K. *)

(** ** 公理模式

    系统指定以编号变元书写的附加公理模式。一致代入为每个
    变元指定任意公式，重复出现的变元使用同一公式。
    空族给出正规模态逻辑 K。 *)

Definition ModalSystem
  := ModalFormula nat → Type.

Fixpoint modal_subst {U V : Type} (σ : U → ModalFormula V)
    (A : ModalFormula U)
  : ModalFormula V
  := match A with
     | m_atom p => σ p
     | ⊥ₘ => ⊥ₘ
     | B ⇒ₘ C => modal_subst σ B ⇒ₘ modal_subst σ C
     | □ₘ B => □ₘ modal_subst σ B
     end.

Definition K
  : ModalSystem
  := λ _, Empty_set.

Definition modal_union (s t : ModalSystem)
  : ModalSystem
  := λ A, s A ∨ t A.

Definition modal_incl (s t : ModalSystem)
  := ∀ A, s A → t A.

(** Each of these schemes uses just variable zero. *)

(** 下列模式只使用编号为零的变元。 *)

Section Schemes.
Let p := m_atom O.

Definition TSchema
  := □ₘ p ⇒ₘ p.

Definition FourSchema
  := □ₘ p ⇒ₘ □ₘ □ₘ p.

Definition DSchema
  := □ₘ p ⇒ₘ ◇ₘ p.

Definition BSchema
  := p ⇒ₘ □ₘ ◇ₘ p.

Definition FiveSchema
  := ◇ₘ p ⇒ₘ □ₘ ◇ₘ p.

End Schemes.

Definition T
  : ModalSystem
  := Here TSchema.

Definition K4
  : ModalSystem
  := Here FourSchema.

Definition KD
  : ModalSystem
  := Here DSchema.

Definition KB
  : ModalSystem
  := Here BSchema.

Definition K5
  : ModalSystem
  := Here FiveSchema.

Definition S4
  := modal_union T K4.

Definition S5
  := modal_union T K5.

(** Case distinction belongs to the object calculus. The box
    rule lifts a derivation only when each of its hypotheses
    has a boxed proof in the ambient context. In particular
    a closed derivation can always be necessitated. *)

(** 分类讨论属于对象演算。必然规则提升推导时，要求其每个假设
    在当前上下文中都有加框的证明。特别地，闭推导总可必然化。 *)

Inductive ModalDeriv {V : Type} (s : ModalSystem)
    : list (ModalFormula V) → ModalFormula V → Type :=
  | m_hyp Γ A : Hyp Γ A → ModalDeriv s Γ A
  | m_absurd Γ A : ModalDeriv s Γ ⊥ₘ → ModalDeriv s Γ A
  | m_intro Γ A B :
      ModalDeriv s (A :: Γ) B → ModalDeriv s Γ (A ⇒ₘ B)
  | m_mp Γ A B :
      ModalDeriv s Γ (A ⇒ₘ B) → ModalDeriv s Γ A → ModalDeriv s Γ B
  | m_cases Γ A B :
      ModalDeriv s (A :: Γ) B → ModalDeriv s ((¬ₘ A) :: Γ) B →
      ModalDeriv s Γ B
  | m_lift Γ Δ A :
      ModalDeriv s Δ A →
      (∀ B, Hyp Δ B → ModalDeriv s Γ (□ₘ B)) →
      ModalDeriv s Γ (□ₘ A)
  | m_axiom Γ A (σ : nat → ModalFormula V) :
      s A → ModalDeriv s Γ (modal_subst σ A).

Arguments m_hyp {_ _ _ _} _.
Arguments m_absurd {_ _ _ _} _.
Arguments m_intro {_ _ _ _ _} _.
Arguments m_mp {_ _ _ _ _} _ _.
Arguments m_cases {_ _ _ _ _} _ _.
Arguments m_lift {_ _ _ _ _} _ _.
Arguments m_axiom {_ _ _ _} _ _.

Notation "Γ '⊢[' s ']' A"
  := (ModalDeriv s Γ A)
  (at level 99, no associativity, format "Γ  ⊢[ s ]  A")
  : modal_scope.

(** ** Structural Rules and Distribution

    Only the boxed assumptions of a lifted derivation
    depend on the surrounding context. *)

(** ** 结构规则与分配律

    在必然规则中，只有加框的假设依赖外层上下文。 *)

Section Rules.
Context {V : Type} {s : ModalSystem}.

#[global]
Instance ModalDeriv_HasHypothesis
  : HasHypothesis (@ModalDeriv V s)
  := {|assume _ _ := m_hyp|}.

Definition m_rename {Γ : list (ModalFormula V)} {A}
    (p : Γ ⊢[s] A)
  : ∀ Δ, context_incl Γ Δ → (Δ ⊢[s] A).
Proof.
  induction p; intros Z i.
  - exact (m_hyp (i _ h)).
  - exact (m_absurd (IHp Z i)).
  - exact (m_intro (IHp _ (lift_rename i _))).
  - exact (m_mp (IHp1 Z i) (IHp2 Z i)).
  - exact (m_cases (A := A) (IHp1 _ (lift_rename i _))
      (IHp2 _ (lift_rename i _))).
  - exact (m_lift p (λ B k, X B k Z i)).
  - exact (m_axiom σ s0).
Defined.

#[global]
Instance ModalDeriv_HasRenaming
  : HasRenaming (@ModalDeriv V s)
  := {|rename_proof _ Δ _ r p := m_rename p Δ r|}.

(** Every proof survives the addition of new axiom schemes. *)

(** 加入新的公理模式后，原有推导仍然有效。 *)

Definition modal_weaken {t : ModalSystem} (i : modal_incl s t)
    {Γ : list (ModalFormula V)} {A} (p : Γ ⊢[s] A)
  : Γ ⊢[t] A.
Proof.
  induction p.
  - exact (m_hyp h).
  - exact (m_absurd IHp).
  - exact (m_intro IHp).
  - exact (m_mp IHp1 IHp2).
  - exact (m_cases IHp1 IHp2).
  - exact (m_lift IHp X).
  - exact (m_axiom σ (i _ s0)).
Defined.

(** Instantiate a scheme with the operand of a box and
    apply modus ponens. *)

(** 将框内的公式代入模式，再使用分离规则。 *)

Definition m_t {Γ : list (ModalFormula V)} {A}
    (t : s TSchema) (p : Γ ⊢[s] □ₘ A)
  : Γ ⊢[s] A
  := m_mp (A := □ₘ A) (m_axiom (A := TSchema) (λ _, A) t) p.

Definition m_four {Γ : list (ModalFormula V)} {A}
    (t : s FourSchema) (p : Γ ⊢[s] □ₘ A)
  : Γ ⊢[s] □ₘ □ₘ A
  := m_mp (A := □ₘ A) (m_axiom (A := FourSchema) (λ _, A) t) p.

Definition necessitate {Γ : list (ModalFormula V)} {A}
    (p : nil ⊢[s] A)
  : Γ ⊢[s] □ₘ A.
Proof. refine (m_lift p _). intros B []. Defined.

Definition box_distribution (A B : ModalFormula V)
  : nil ⊢[s] □ₘ (A ⇒ₘ B) ⇒ₘ □ₘ A ⇒ₘ □ₘ B.
Proof.
  do 2 apply m_intro.
  refine (m_lift (Δ := A :: (A ⇒ₘ B) :: nil) _ _).
  - refine (m_mp (A := A) _ newest).
    apply m_hyp. exact (inr (inl here)).
  - intros C [e|[e|[]]]; destruct e.
    + exact newest.
    + apply m_hyp. exact (inr (inl here)).
Defined.

End Rules.
