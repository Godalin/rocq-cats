From Cats Require Export
  Logic.Core.

(** * Truth, Conjunction and Implication

    The grammar fixes the available connectives. Every
    intermediate formula in a derivation belongs to the
    same language as its premises and conclusion. *)

(** * 真、合取与蕴涵

    文法规定可用的联结词。推导中每个中间公式与前提、结论
    都属于同一语言。 *)

Inductive Formula (V : Type) : Type :=
  | atom : V → Formula V
  | truth : Formula V
  | conjF : Formula V → Formula V → Formula V
  | implF : Formula V → Formula V → Formula V.

Arguments atom {_} _.
Arguments truth {_}.
Arguments conjF {_} _ _.
Arguments implF {_} _ _.

Declare Scope imp_meet_scope.
Delimit Scope imp_meet_scope with imp_meet.
Bind Scope imp_meet_scope with Formula.

Notation "'⊤ᵢ'"
  := truth
  (at level 0)
  : imp_meet_scope.

Infix "∧ᵢ"
  := conjF
  (at level 80, right associativity)
  : imp_meet_scope.

Infix "⇒ᵢ"
  := implF
  (at level 90, right associativity)
  : imp_meet_scope.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.

(** ** Natural Deduction

    Hypotheses are positions, so two occurrences of the same
    formula remain distinct. Implication introduction discharges
    the first position. *)

(** ** 自然演绎

    假设按位置选取，同一公式的两次出现仍可区分。
    蕴涵引入解除首位置的假设。 *)

Inductive Deriv@{b} {V : Type@{b}} (Γ : list (Formula V))
    : Formula V → Type@{b} :=
  | hyp {A} : Hyp@{b Set Set} Γ A → Deriv Γ A
  | truth_i : Deriv Γ ⊤ᵢ
  | and_i {A B} : Deriv Γ A → Deriv Γ B → Deriv Γ (A ∧ᵢ B)
  | and_l {A B} : Deriv Γ (A ∧ᵢ B) → Deriv Γ A
  | and_r {A B} : Deriv Γ (A ∧ᵢ B) → Deriv Γ B
  | imp_i {A B} : Deriv (A :: Γ) B → Deriv Γ (A ⇒ᵢ B)
  | imp_e {A B} : Deriv Γ (A ⇒ᵢ B) → Deriv Γ A → Deriv Γ B.

Arguments hyp {_ _ _} _.
Arguments truth_i {_ _}.
Arguments and_i {_ _ _ _} _ _.
Arguments and_l {_ _ _ _} _.
Arguments and_r {_ _ _ _} _.
Arguments imp_i {_ _ _ _} _.
Arguments imp_e {_ _ _ _} _ _.

Infix "⊢ᵢ"
  := Deriv
  (at level 99, no associativity)
  : imp_meet_scope.

Definition newest {V : Type} {Γ : list (Formula V)} {A}
  : A :: Γ ⊢ᵢ A
  := hyp (Γ := A :: Γ) (A := A) (inl here).

Definition ProofArrow {V : Type} (A B : Formula V)
  := A :: nil ⊢ᵢ B.
