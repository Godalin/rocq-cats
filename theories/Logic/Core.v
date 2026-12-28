From Cats Require Export Meta.

#[local]
Open Scope list_scope.

(** * Finite Contexts and Consequence

    A context lists formulas, newest first. Positions distinguish
    repeated occurrences without deciding equality of formulas. *)

(** * 有限上下文与后承

    上下文按新假设在前的顺序列出公式。位置区分重复的假设，
    无须判定公式相等。 *)

Inductive Here {F : Type} (A : F) : F → Type :=
  | here : Here A A.

Arguments here {_ _}.

Fixpoint Hyp {F : Type} (Γ : list F) (A : F)
  : Type
  := match Γ with
     | nil => Empty_set
     | B :: Δ => Here B A ∨ Hyp Δ A
     end.

(** A consequence relation assigns a type of witnesses to each
    sequent. No structural rules are implicit in this type. *)

(** 后承关系为每个相继式指定见证类型。此类型不预设结构规则。 *)

Definition Consequence (F : Type)
  := list F → F → Type.

(** Inclusion translates witnesses, possibly between different
    universes. *)

(** 包含关系将见证从一方传到另一方，允许两者的宇宙不同。 *)

Definition consequence_incl {F : Type}
    (R : Consequence F) (S : Consequence F)
  := ∀ Γ A, R Γ A → S Γ A.

Declare Scope logic_scope.
Delimit Scope logic_scope with logic.

Infix "⊑ₗ"
  := consequence_incl
  (at level 70, no associativity)
  : logic_scope.
