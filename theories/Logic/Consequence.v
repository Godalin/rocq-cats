From Cats.Logic Require Export
  Structural.
From Cats.Order Require Export Predicate.

#[local]
Open Scope logic_scope.
#[local]
Open Scope order_scope.

(** * Comparing Consequence Relations

    Compare relations by translating evidence sequent by sequent.
    Mutual inclusion supplies the setoid equality. *)

(** * 比较后承关系

    按每个相继式的见证能否传递来排序。双向包含给出广集相等。 *)

Definition ConsequencePoset (F : Type)
  : Poset.
Proof.
  refine (@PosetOfRelation (Consequence F) consequence_incl _).
  split.
  - exact (λ _ _ _ p, p).
  - exact (λ _ _ _ h k Γ A p, k Γ A (h Γ A p)).
Defined.

(** * Satisfaction over One Language

    The setoid of models supplies the equality used to compare
    translations. Satisfaction must respect that equality. *)

(** * 固定语言上的满足关系

    模型广集指定用于比较翻译的相等。满足关系须尊重此相等。 *)

Minks.Mixin HasSatisfaction (F : Type) (M : SetC)
  :=
  { models : F → M → Type
  ; models_proper (A : F) :: Proper ([≈S] ==> iffT) (models A)
  }.

Arguments models {_ _ _} _ _.

Minks.Struct Semantics (F : Type)
  extends SetBase
  with  hasSatisfaction : HasSatisfaction [F, baseSet].

(** When a presentation provides only observations, two models
    agree exactly when they satisfy the same formulas. *)

(** 若给定的模型仅通过公式观察，满足相同公式就表示模型相等。 *)

Definition SemanticsOfPredicate {F M : Type} (sat : M → F → Type)
  : Semantics F.
Proof.
  refine (MakeSemantics F (PredicateFamilyPoset sat)
    {|models A m := sat m A; models_proper := _|}).
  intros A m n [h k]. exact (h A, k A).
Defined.

(** ** Semantic Consequence

    A model of the context supplies evidence at every position.
    Consequence asks for a conclusion in every such model. *)

(** ** 语义后承

    满足上下文的模型为每个位置给出证据。语义后承要求在每个
    这样的模型中得到结论。 *)

Section SemanticConsequence.
Context {F : Type} (S : Semantics F).

Definition models_all (m : S) (Γ : list F)
  := ∀ B, Hyp Γ B → models B m.

Definition is_countermodel (m : S) (Γ : list F) (A : F)
  := models_all m Γ ∧ ¬ models A m.

Definition consequence
  : Consequence F
  := λ Γ A, ∀ m : S, models_all m Γ → models A m.

Definition is_sound (D : Consequence F)
  := D ⊑ₗ consequence.

Definition is_complete (D : Consequence F)
  := consequence ⊑ₗ D.

End SemanticConsequence.

Notation "Γ '⊨[' S ']' A"
  := (consequence S Γ A)
  (at level 99, no associativity, format "Γ  ⊨[ S ]  A")
  : logic_scope.

(** Hypotheses and simultaneous substitution are valid for
    every satisfaction relation. A countermodel rules out
    a derivation in any sound calculus. *)

(** 对任意满足关系，假设规则和同时代入都成立。
    一个反模型就能排除任意可靠演算中的推导。 *)

Section ConsequenceLaws.
Context {F : Type} {S : Semantics F}.

#[global]
Instance consequence_HasHypothesis
  : HasHypothesis (consequence S)
  := {|assume Γ A i m h := h A i|}.

#[global]
Instance consequence_HasSubstitution
  : HasSubstitution (consequence S)
  := {|subst_proof Γ Δ A ρ d m h := d m (λ B i, ρ B i m h)|}.

#[global]
Instance consequence_HasRenaming
  : HasRenaming (consequence S)
  := RenamingOfSubstitution.

Definition countermodel_refutes {D : Consequence F} {Γ A}
    (s : is_sound S D) {m : S} (c : is_countermodel S m Γ A)
  : ¬ D Γ A
  := λ d, snd c (s Γ A d m (fst c)).

End ConsequenceLaws.

(** Any two sound and complete semantics for one calculus have
    the same consequences. Neither direction compares models. *)

(** 对同一演算可靠且完备的两套语义具有相同的后承。
    两个方向都无须比较模型。 *)

Definition complete_sound_incl {F : Type} {D : Consequence F}
    {S : Semantics F} {T : Semantics F}
    (c : is_complete S D) (s : is_sound T D)
  : consequence S ⊑ₗ consequence T
  := λ Γ A p, s Γ A (c Γ A p).

Definition adequate_equiv {F : Type} {D : Consequence F}
    {S T : Semantics F}
    (s : is_sound S D) (c : is_complete S D)
    (t : is_sound T D) (k : is_complete T D)
  : (consequence S : ConsequencePoset F) ≈S consequence T
  := (complete_sound_incl c t, complete_sound_incl k s).
