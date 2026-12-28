From Cats Require Export Meta.

(** * Intuitionistic Propositional Calculus

    Atoms are arbitrary labels. Negation abbreviates implication
    into falsity. Formula constructors belong to the object
    language, separate from the connectives of Rocq. *)

(** * 直觉主义命题演算

    原子命题可以使用任意标签。否定是蕴含假命题的缩写。
    公式的构造子属于对象语言，与 Rocq 的逻辑联结词区分。 *)

Inductive Formula (V : Type) : Type :=
  | atom : V → Formula V
  | truth : Formula V
  | falsity : Formula V
  | conjF : Formula V → Formula V → Formula V
  | disjF : Formula V → Formula V → Formula V
  | implF : Formula V → Formula V → Formula V.

Arguments atom {_} _.
Arguments truth {_}.
Arguments falsity {_}.
Arguments conjF {_} _ _.
Arguments disjF {_} _ _.
Arguments implF {_} _ _.

Declare Scope ipc_scope.
Delimit Scope ipc_scope with ipc.
Bind Scope ipc_scope with Formula.

Notation "'⊤ᵢ'"
  := truth
  (at level 0)
  : ipc_scope.

Notation "'⊥ᵢ'"
  := falsity
  (at level 0)
  : ipc_scope.

Infix "∧ᵢ"
  := conjF
  (at level 80, right associativity)
  : ipc_scope.

Infix "∨ᵢ"
  := disjF
  (at level 85, right associativity)
  : ipc_scope.

Infix "⇒ᵢ"
  := implF
  (at level 90, right associativity)
  : ipc_scope.

Notation "'¬ᵢ' A"
  := (implF A falsity)
  (at level 75, right associativity)
  : ipc_scope.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** ** Assumptions and Natural Deduction

    A context is a finite list, newest assumption first.
    A position selects a particular occurrence even if two
    hypotheses have the same formula. No decision procedure
    for equality of atoms is required. *)

(** ** 假设与自然演绎

    上下文是有限列表，新假设置于表头。位置选定假设的一次出现，
    即使公式相同也能区分。不要求原子命题的相等可判定。 *)

Inductive Here {V : Type} (A : Formula V) : Formula V → Type :=
  | here : Here A A.

Arguments here {_ _}.

Fixpoint Hyp {V : Type} (Γ : list (Formula V)) (A : Formula V)
  : Type
  := match Γ with
     | nil => Empty_set
     | B :: Δ => Here B A ∨ Hyp Δ A
     end.

(** Trees retain the branch selected at disjunction introduction
    and the two subderivations used for case analysis. *)

(** 推导树保留析取引入时选择的分支，以及分类讨论的两棵子推导。 *)

Inductive Deriv {V : Type} (Γ : list (Formula V))
    : Formula V → Type :=
  | hyp {A} : Hyp Γ A → Deriv Γ A
  | truth_i : Deriv Γ ⊤ᵢ
  | false_e {A} : Deriv Γ ⊥ᵢ → Deriv Γ A
  | and_i {A B} : Deriv Γ A → Deriv Γ B → Deriv Γ (A ∧ᵢ B)
  | and_l {A B} : Deriv Γ (A ∧ᵢ B) → Deriv Γ A
  | and_r {A B} : Deriv Γ (A ∧ᵢ B) → Deriv Γ B
  | or_l {A B} : Deriv Γ A → Deriv Γ (A ∨ᵢ B)
  | or_r {A B} : Deriv Γ B → Deriv Γ (A ∨ᵢ B)
  | or_e {A B C} : Deriv Γ (A ∨ᵢ B) →
      Deriv (A :: Γ) C → Deriv (B :: Γ) C → Deriv Γ C
  | imp_i {A B} : Deriv (A :: Γ) B → Deriv Γ (A ⇒ᵢ B)
  | imp_e {A B} : Deriv Γ (A ⇒ᵢ B) → Deriv Γ A → Deriv Γ B.

Arguments hyp {_ _ _} _.
Arguments truth_i {_ _}.
Arguments false_e {_ _ _} _.
Arguments and_i {_ _ _ _} _ _.
Arguments and_l {_ _ _ _} _.
Arguments and_r {_ _ _ _} _.
Arguments or_l {_ _ _ _} _.
Arguments or_r {_ _ _ _} _.
Arguments or_e {_ _ _ _ _} _ _ _.
Arguments imp_i {_ _ _ _} _.
Arguments imp_e {_ _ _ _} _ _.

Infix "⊢ᵢ"
  := Deriv
  (at level 99, no associativity)
  : ipc_scope.

(** A theorem needs no assumptions. *)

(** 定理无需假设。 *)

Notation "'⊢ᵢ' A"
  := (Deriv nil A)
  (at level 99, A at next level)
  : ipc_scope.
