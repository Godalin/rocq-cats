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

(** A context map sends each occurrence to an occurrence of
    the same formula. It need not be injective or surjective. *)

(** 上下文映射把每个假设位置送到相同公式的一个位置，
    不要求单射或满射。 *)

Definition context_incl {F : Type} (Γ Δ : list F)
  := ∀ A, Hyp Γ A → Hyp Δ A.

(** ** Concatenating Contexts

    Each position belongs to one of the two lists, even when
    a formula occurs on both sides of the boundary. *)

(** ** 上下文拼接

    即使两个上下文中出现相同的公式，每个位置仍然只来自
    其中一侧。 *)

Section Concatenation.
Context {F : Type}.

Definition hyp_left (Γ Δ : list F)
  : context_incl Γ (Γ ++ Δ).
Proof.
  induction Γ as [|B Γ ih]; intros A i.
  - destruct i.
  - destruct i as [e|i].
    + left. exact e.
    + right. exact (ih A i).
Defined.

Definition hyp_right (Γ Δ : list F)
  : context_incl Δ (Γ ++ Δ).
Proof.
  induction Γ as [|B Γ ih]; intros A i.
  - exact i.
  - right. exact (ih A i).
Defined.

Definition hyp_split (Γ Δ : list F)
  : ∀ A, Hyp (Γ ++ Δ) A → Hyp Γ A ∨ Hyp Δ A.
Proof.
  induction Γ as [|B Γ ih]; intros A i.
  - right. exact i.
  - destruct i as [e|i].
    + left. left. exact e.
    + destruct (ih A i) as [p|p].
      * left. right. exact p.
      * right. exact p.
Defined.

End Concatenation.

(** ** Consequence Relations *)

(** ** 后承关系 *)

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
