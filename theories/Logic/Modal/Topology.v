From Cats.Logic.Modal Require Export Godel.

#[local]
Open Scope order_scope.
#[local]
Open Scope modal_scope.

(** * S4 and the Interior Operator

    Interpret box by the interior of a predicate. The basis
    keeps this interpretation in the membership universe.
    Atomic predicates need not be open. *)

(** * S4 与内部算子

    将框解释为谓词的内部。基使这项解释留在隶属宇宙中。
    原子谓词无须是开集。 *)

Section Interior.
Universes u e m o.
Constraint u <= m.
Context {X : TopSpace@{u e m o}} `{!HasBasis X}.

Definition interior_box (U : X → Type@{m}) (x : X)
  := interior (X := X) U x.

Definition interior_box_IsModalOperator
  : IsModalOperator X interior_box.
Proof.
  constructor.
  - intros P p x. apply (snd (interior_neighborhood _ x)).
    exists (λ _, unit). exact (open_full, (tt, λ y _, p y)).
  - intros P Q x f p.
    destruct (fst (interior_neighborhood _ x) f)
      as [U [a [u i]]].
    destruct (fst (interior_neighborhood _ x) p)
      as [W [b [w j]]].
    apply (snd (interior_neighborhood _ x)).
    exists (λ y, U y ∧ W y).
    exact (open_inter a b, ((u, w),
      λ y h, i y (fst h) (j y (snd h)))).
Defined.

Definition top_modal_eval {V : Type} (v : V → X → Type@{m})
  := modal_eval v interior_box.

(** The extra schemes of S4 express contraction of interior
    and the fact that its result is already open. *)

(** S4 的附加模式表示内部包含于原集合，且所得集合已开。 *)

Definition interior_s4 {V : Type} (v : V → X → Type@{m})
    (A : ModalFormula nat) (h : S4 A)
  : ∀ σ x, top_modal_eval v (modal_subst σ A) x.
Proof.
  destruct h as [e|e]; destruct e; intros σ x p.
  - exact (neighborhood_contains x
      (fst (interior_neighborhood _ x) p)).
  - apply (snd (interior_neighborhood _ x)).
    exact (open_neighborhood x
      (U := interior (X := X) (top_modal_eval v (σ O))) openness p).
Defined.

(** The open interpretation of an atom is the interior
    of its modal valuation. The implication clause then
    takes the interior of pointwise implication on both
    sides of the translation. *)

(** 原子的开集解释是其模态赋值的内部。于是翻译两侧的蕴含
    都取逐点蕴含的内部。 *)

Context {V : Type} (v : V → X → Type@{m})
  (dec : ∀ A x, Decision (top_modal_eval v A x)).

Let opens (p : V) : OpenSet X := interior (X := X) (v p).

Definition godel_interior (A : Formula V)
  : ∀ x, forces opens x A ↔ top_modal_eval v (godel A) x.
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j]; intro x.
  - reflexivity.
  - split; [exact (λ _ a, a)|exact (λ _, tt)].
  - split; [apply forces_false|intros []].
  - exact (decode_and (i x) (j x)
      (dec (godel A) x) (dec (godel B) x)).
  - transitivity (forces opens x A ∨ forces opens x B).
    + exact (forces_or opens x A B).
    + exact (decode_or (i x) (j x) (dec (godel A) x)).
  - split; intro h.
    + destruct (fst (forces_imp opens x A B) h) as [U [p [u f]]].
      apply (snd (interior_neighborhood _ x)). exists U.
      exact (p, (u, λ y a b, fst (j y) (f y a (snd (i y) b)))).
    + destruct (fst (interior_neighborhood _ x) h) as [U [p [u f]]].
      apply (snd (forces_imp opens x A B)). exists U.
      exact (p, (u, λ y a b, snd (j y) (f y a (fst (i y) b)))).
Defined.

End Interior.

(** ** Alexandrov Spaces

    At a world the interior of a predicate amounts to its
    truth at every successor. Apply this at each box. *)

(** ** 亚历山德罗夫空间

    一个世界属于某谓词的内部，当且仅当所有后继都满足该谓词。
    在每个框处应用此事实。 *)

Section Alexandrov.
Universes u e r m o.
Context {P : Preorder@{u e r}} {V : Type} (v : V → P → Type@{m}).
Let X := AlexSpace@{u e r m o} P.
Let E := modal_eval v (box (PreorderFrame P)).

Definition alex_modal_truth (A : ModalFormula V)
  : ∀ x : P, @top_modal_eval X (AlexSpace_HasBasis P) V v A x
    ↔ E A x.
Proof.
  induction A as [p| |A i B j|A i]; intro x.
  - reflexivity.
  - reflexivity.
  - split; intros f a.
    + exact (fst (j x) (f (snd (i x) a))).
    + exact (snd (j x) (f (fst (i x) a))).
  - split.
    + intros h y a. apply (fst (i y)).
      refine (fst (alex_neighborhood x _) _ y a).
      exact (fst (@interior_neighborhood X (AlexSpace_HasBasis P)
        _ x) h).
    + intro h. apply (snd (@interior_neighborhood X
        (AlexSpace_HasBasis P) _ x)).
      apply (snd (alex_neighborhood x _)).
      intros y a. exact (snd (i y) (h y a)).
Defined.

End Alexandrov.

(** ** Topological Soundness and Completeness

    Each pointed space supplies decisions for formula truth.
    Finite S4 models supply these decisions automatically
    on their associated Alexandrov spaces. *)

(** ** 拓扑可靠性与完备性

    每个带点空间提供公式真值的判定。有限 S4 模型可为其
    对应的亚历山德罗夫空间自动提供这些判定。 *)

Definition ModalTopSemantics@{u e m o +} (V : Type)
  : Semantics (ModalFormula V)
  := SemanticsOfPredicate
    (λ (p : ∃ X : TopSpace@{u e m o}, ∃ B : HasBasis X,
         ∃ v : HasValuation V X,
           (∀ A x, Decision
             (@top_modal_eval X B V (@holds V X v) A x)) * X) A,
      let '(X; (B; (v; (_, x)))) := p in
      @top_modal_eval X B V (@holds V X v) A x).

Definition modal_top_sound {V : Type}
  : is_sound (ModalTopSemantics V) (ModalDeriv S4).
Proof.
  intros Γ A p [X [B [v [d x]]]].
  exact (@operator_sound _ _ _ (@interior_box_IsModalOperator X B)
    (@holds V X v) S4 (@interior_s4 X B V (@holds V X v))
    d Γ A p x).
Defined.

Definition FiniteS4ToTop (V : Type)
  : ModelTranslation (FiniteModalSemantics S4 V)
      (ModalTopSemantics V).
Proof.
  unshelve refine (TranslationToPredicate _ _).
  - intros [M x].
    pose (P := S4Preorder (S4ModelFrame M)).
    exists (AlexSpace P), (AlexSpace_HasBasis P).
    exists (KripkeModel_hasValuation V M). split; [|exact x].
    intros A y. exact (decision_iff
      (alex_modal_truth (P := P) (@holds V M _) A y)
      (modal_decision M A y)).
  - intros [M x] A. symmetry.
    exact (alex_modal_truth
      (P := S4Preorder (S4ModelFrame M))
      (@holds V M _) A x).
Defined.

Definition modal_top_complete {V : Type}
    (d : ∀ p q : V, Decision (p = q))
  : is_complete (ModalTopSemantics V) (ModalDeriv S4)
  := translation_complete (FiniteS4ToTop V)
    (finite_modal_complete d S4).
