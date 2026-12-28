From Cats.Logic Require Export Core.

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

(** ** Natural Deduction

    The family [L] specifies the additional axioms of an
    extension. IPC uses the empty family.
    Trees retain the branch selected at disjunction introduction
    and the two subderivations used for case analysis. *)

(** ** 自然演绎

    [L] 指定扩张系统的附加公理族，IPC 使用空族。
    推导树保留析取引入时选择的分支，以及分类讨论的两棵子推导。 *)

Inductive ND {V : Type} (L : Formula V → Type)
    (Γ : list (Formula V))
    : Formula V → Type :=
  | hyp {A} : Hyp Γ A → ND L Γ A
  | truth_i : ND L Γ ⊤ᵢ
  | false_e {A} : ND L Γ ⊥ᵢ → ND L Γ A
  | and_i {A B} : ND L Γ A → ND L Γ B → ND L Γ (A ∧ᵢ B)
  | and_l {A B} : ND L Γ (A ∧ᵢ B) → ND L Γ A
  | and_r {A B} : ND L Γ (A ∧ᵢ B) → ND L Γ B
  | or_l {A B} : ND L Γ A → ND L Γ (A ∨ᵢ B)
  | or_r {A B} : ND L Γ B → ND L Γ (A ∨ᵢ B)
  | or_e {A B C} : ND L Γ (A ∨ᵢ B) →
      ND L (A :: Γ) C → ND L (B :: Γ) C → ND L Γ C
  | imp_i {A B} : ND L (A :: Γ) B → ND L Γ (A ⇒ᵢ B)
  | imp_e {A B} : ND L Γ (A ⇒ᵢ B) → ND L Γ A → ND L Γ B
  | extra {A} : L A → ND L Γ A.

Arguments hyp {_ _ _ _} _.
Arguments truth_i {_ _ _}.
Arguments false_e {_ _ _ _} _.
Arguments and_i {_ _ _ _ _} _ _.
Arguments and_l {_ _ _ _ _} _.
Arguments and_r {_ _ _ _ _} _.
Arguments or_l {_ _ _ _ _} _.
Arguments or_r {_ _ _ _ _} _.
Arguments or_e {_ _ _ _ _ _} _ _ _.
Arguments imp_i {_ _ _ _ _} _.
Arguments imp_e {_ _ _ _ _} _ _.
Arguments extra {_ _ _ _} _.

Notation "Γ '⊢ₚ[' L ']' A"
  := (ND L Γ A)
  (at level 99, no associativity, format "Γ  ⊢ₚ[ L ]  A")
  : ipc_scope.

Definition Deriv {V : Type}
  := @ND V (λ _, Empty_set).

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
