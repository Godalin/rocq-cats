From Cats.Logic.Modal Require Export Core.
From Cats.Logic Require Export
  Finite
  Translation.
From Cats.Logic.Kripke Require Export Finite.

#[local]
Open Scope modal_scope.
#[local]
Open Scope logic_scope.

(** * Modal Semantics

    Interpretation is parameterized by an operator on
    predicates. On a Kripke model it is the universal
    quantifier over accessible worlds. *)

(** * 模态语义

    解释以谓词上的算子为参数。在克里普克模型中，这个算子
    对所有可达世界作全称量化。 *)

Fixpoint modal_eval@{a u m} {V : Type@{a}} {X : Type@{u}}
    (v : V → X → Type@{m})
    (op : (X → Type@{m}) → X → Type@{m})
    (A : ModalFormula V)
  : X → Type@{m}
  := match A with
     | m_atom p => v p
     | ⊥ₘ => λ _, Empty_set
     | B ⇒ₘ C => λ x, modal_eval v op B x → modal_eval v op C x
     | □ₘ B => op (modal_eval v op B)
     end.

Definition modal_forces {V : Type} (M : KripkeModel V)
  := modal_eval (@holds V M _) (box M).

#[global]
Instance modal_forces_proper {V : Type} (M : KripkeModel V)
    (A : ModalFormula V)
  : Proper ([≈S] ==> iffT) (modal_forces M A).
Proof.
  induction A as [p| |A i B j|A i].
  - exact (holds_proper p).
  - intros x y e. reflexivity.
  - intros x y e. split; intros h a.
    + exact (fst (j x y e) (h (snd (i x y e) a))).
    + exact (snd (j x y e) (h (fst (i x y e) a))).
  - exact (box_proper M (modal_forces M A)).
Defined.

(** ** Validity of Schemes

    A frame validates a system when every additional scheme
    holds under all respectful valuations. Unions split
    this obligation into the two original ones. *)

(** ** 模式的有效性

    若每条附加公理模式对所有保相等的赋值都成立，框架就满足
    这个系统。并集上的要求可分解为原来两个系统上的要求。 *)

Definition frame_valid {V : Type} (F : KripkeFrame)
    (A : ModalFormula V)
  := ∀ (v : HasValuation V F) (x : F),
    modal_forces (KripkeModelOfKripkeFrame V F v) A x.

Minks.Mixin IsModalFrame (s : ModalSystem) (W : SetC)
  extends HasAccess W
  :=
  { frame_axioms : ∀ A, s A →
      frame_valid (MakeKripkeFrame W _) A
  }.

Arguments frame_axioms {_ _ _ _} _ _.

Definition union_frame (s t : ModalSystem) (F : KripkeFrame)
  : IsModalFrame (modal_union s t) F ↔
    (IsModalFrame s F ∧ IsModalFrame t F).
Proof.
  split.
  - intros [h]. split; constructor; intros A i.
    + exact (h A (inl i)).
    + exact (h A (inr i)).
  - intros [[h] [k]]. constructor. intros A [i|i].
    + exact (h A i).
    + exact (k A i).
Defined.

(** Substitute formulas by interpreting each numbered
    variable as the truth set of its replacing formula. *)

(** 将每个编号变元解释为替换公式的真值集，从而解释代入。 *)

Section Substitution.
Context {V : Type} (M : KripkeModel V) (σ : nat → ModalFormula V).

Definition SubstValuation
  : HasValuation nat M
  := {|holds n := modal_forces M (σ n)
      ; holds_proper n := modal_forces_proper M (σ n)
      |}.

Definition subst_truth (A : ModalFormula nat)
  : ∀ x, modal_forces M (modal_subst σ A) x ↔
    modal_forces (KripkeModelOfKripkeFrame nat M SubstValuation)
      A x.
Proof.
  induction A as [p| |A i B j|A i]; intro x.
  - reflexivity.
  - reflexivity.
  - split; intros f a.
    + exact (fst (j x) (f (snd (i x) a))).
    + exact (snd (j x) (f (fst (i x) a))).
  - split; intros h y a.
    + exact (fst (i y) (h y a)).
    + exact (snd (i y) (h y a)).
Defined.

End Substitution.

(** ** Effective Finite Models

    The calculus includes classical cases. On these models
    every instance can be decided by finite search. *)

(** ** 可计算的有限模型

    演算包含经典分类讨论。在这些模型中，每个实例都可以通过
    有限搜索判定。 *)

Minks.Mixin HasAccessDecision (W : SetC)
  extends HasAccess W
  :=
  { access_decision (x y : W) : Decision (access x y)
  }.

Minks.Mixin HasAtomDecision (V : Type) (W : SetC)
  extends HasValuation V W
  :=
  { atom_decision (p : V) (x : W) : Decision (holds p x)
  }.

Minks.Struct FiniteModalModel (s : ModalSystem) (V : Type)
  extends KripkeModel V
  with  isModalFrame : IsModalFrame [s, baseSet, hasAccess],
        hasFiniteCover : HasFiniteCover,
        hasAccessDecision : HasAccessDecision,
        hasAtomDecision :
          HasAtomDecision [V, baseSet, hasValuation].

Definition modal_decision {s : ModalSystem} {V : Type}
    (M : FiniteModalModel s V) (A : ModalFormula V)
  : ∀ x : M, Decision (modal_forces M A x).
Proof.
  induction A as [p| |A i B j|A i]; intro x.
  - exact (atom_decision p x).
  - right. intros [].
  - destruct (i x) as [a|n].
    + destruct (j x) as [b|m].
      * left. exact (λ _, b).
      * right. exact (λ h, m (h a)).
    + left. intro a. destruct (n a).
  - exact (@box_decision M _ access_decision
      (modal_forces M A) _ i x).
Defined.

(** ** Soundness for Necessity Operators

    A normal operator preserves truth and distributes over
    implication. This suffices to lift a proof from any
    finite list of boxed assumptions. The model supplies
    decisions for classical case splits. *)

(** ** 必然算子的可靠性

    正规算子保持真且对蕴含满足分配律。这足以从有限个加框
    假设提升推导。经典分类讨论所需的判定由模型给出。 *)

Minks.Mixin IsModalOperator@{u m +}
    (X : Type@{u}) (op : (X → Type@{m}) → X → Type@{m})
  :=
  { op_nec (P : X → Type@{m}) : (∀ x, P x) → ∀ x, op P x
  ; op_dist (P Q : X → Type@{m}) (x : X) :
      op (λ y, P y → Q y) x → op P x → op Q x
  }.

(** Lift a finite context one premise at a time and then
    interpret each rule by induction on its derivation. *)

(** 逐个提升有限上下文中的前提，再对推导归纳解释各条规则。 *)

Section Soundness.
Universe m.
Context {V X : Type}
  (op : (X → Type@{m}) → X → Type@{m})
  `{!IsModalOperator X op}
  (v : V → X → Type@{m}).
Let E := modal_eval v op.

Definition lift_context (Γ : list (ModalFormula V))
  : ∀ Q : X → Type@{m},
    (∀ x, (∀ B, Hyp Γ B → E B x) → Q x) →
    ∀ x, (∀ B, Hyp Γ B → op (E B) x) → op Q x.
Proof.
  induction Γ as [|A Γ ih]; intros Q f x h.
  - refine (op_nec Q _ x).
    intro y. apply f. intros B [].
  - refine (op_dist (E A) Q x _ (h A (inl here))).
    refine (ih _ _ x (λ B k, h B (inr k))).
    intros y p a. apply f. intros B [e|k].
    + destruct e. exact a.
    + exact (p B k).
Defined.

Definition operator_sound (s : ModalSystem)
    (laws : ∀ A, s A → ∀ σ x, E (modal_subst σ A) x)
    (dec : ∀ A x, Decision (E A x))
    {Γ A} (d : Γ ⊢[s] A)
  : ∀ x, (∀ B, Hyp Γ B → E B x) → E A x.
Proof.
  induction d as [Γ A i|Γ A p ih|Γ A B p ih|Γ A B p i q j|
    Γ A B p i q j|Γ Δ A p i q j|Γ A σ a];
    intros x h.
  - exact (h A i).
  - destruct (ih x h).
  - intro a. apply (ih x). intros C [e|k].
    + destruct e. exact a.
    + exact (h C k).
  - exact (i x h (j x h)).
  - destruct (dec A x) as [a|n].
    + apply (i x). intros C [e|k];
        [destruct e; exact a|exact (h C k)].
    + apply (j x). intros C [e|k];
        [destruct e; exact n|exact (h C k)].
  - exact (lift_context Δ (E A) i x (λ B k, j B k x h)).
  - exact (laws A a σ x).
Defined.

End Soundness.

(** ** Kripke Soundness

    Arbitrary models carry pointwise decisions for formulas.
    In the finite semantics they are computed from decisions
    for edges and atoms. *)

(** ** 克里普克可靠性

    一般模型显式给出公式在各点的判定。有限语义中可从边和原子
    的判定计算出这些判定。 *)

Definition box_IsModalOperator (F : KripkeFrame)
  : IsModalOperator F (box F).
Proof.
  constructor.
  - exact (λ P p x y _, p y).
  - exact (λ P Q x f p y a, f y a (p y a)).
Defined.

Definition ModalSemantics (s : ModalSystem) (V : Type)
  : Semantics (ModalFormula V)
  := SemanticsOfPredicate
    (λ (m : ∃ M : KripkeModel V, IsModalFrame s M *
         ((∀ A x, Decision (modal_forces M A x)) * M)) A,
      let '(M; (_, (_, x))) := m in modal_forces M A x).

Definition FiniteModalSemantics (s : ModalSystem) (V : Type)
  : Semantics (ModalFormula V)
  := SemanticsOfPredicate
    (λ (m : ∃ M : FiniteModalModel s V, M) A,
      let '(M; x) := m in modal_forces M A x).

Definition FiniteToModal (s : ModalSystem) (V : Type)
  : ModelTranslation (FiniteModalSemantics s V)
      (ModalSemantics s V).
Proof.
  unshelve refine (TranslationToPredicate _ _).
  - intros [M x].
    exact ((M : KripkeModel V);
      (FiniteModalModel_isModalFrame _ _ M, (modal_decision M, x))).
  - intros [M x] A. reflexivity.
Defined.

Definition modal_sound {s : ModalSystem} {V : Type}
  : is_sound (ModalSemantics s V) (ModalDeriv s).
Proof.
  intros Γ A p [M [h [d x]]].
  refine (@operator_sound _ _ _ (box_IsModalOperator M)
    (@holds V M _) s _ d Γ A p x).
  intros B b σ y. apply (snd (subst_truth M σ B y)).
  exact (@frame_axioms s M _ h B b (SubstValuation M σ) y).
Defined.

Definition finite_modal_sound {s : ModalSystem} {V : Type}
  : is_sound (FiniteModalSemantics s V) (ModalDeriv s)
  := translation_sound (FiniteToModal s V) modal_sound.
