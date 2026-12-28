From Cats.Logic.IPC Require Export Finite Saturation Semantics.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope logic_scope.
#[local]
Open Scope list_scope.

(** * Finite Countermodels

    Order positions by inclusion of their labels. Equality is
    mutual inclusion. Atomic truth is membership in a label. *)

(** * 有限反模型

    位置按标签的包含关系排序，双向包含给出相等。
    原子成立即它出现在标签中。 *)

Section Worlds.
Context {V : Type} (W : list (list (Formula V))).

Definition LabelPoset
  : Poset.
Proof.
  refine (@PosetOfRelation (Fin (length W))
    (λ i j, context_incl (label_at W i) (label_at W j)) _).
  split.
  - exact (λ _ _ k, k).
  - exact (λ _ _ _ f g A k, g A (f A k)).
Defined.

Definition LabelPoset_HasFiniteCover
  : HasFiniteCover LabelPoset.
Proof.
  refine
    {|finite_count := length W
    ; finite_enum := MakeFunS_resp
        {|resp_func (i : FinS (length W)) := (i : LabelPoset)
        ; resp_proper := _
        |}
    ; finite_cover := _
    |}.
  intro i. exists i. reflexivity.
Defined.

Definition LabelValuation (p : V)
  : UpperSet LabelPoset.
Proof.
  refine (MakeUpperSet LabelPoset
    (λ i, Hyp (label_at W i) (atom p)) _).
  constructor. intros i j h. exact (h (atom p)).
Defined.

(** ** Truth Lemma

    Positive implications persist by inclusion. For a negative
    implication, saturation supplies a particular successor
    where the antecedent holds and the consequent fails. *)

(** ** 真值引理

    成立的蕴含式沿包含关系保持。缺少蕴含式时，饱和性给出
    一个具体后继，在那里前件成立而后件不成立。 *)

Context {L : list (Formula V)} (cl : subformula_closed L)
  (sat : saturated L W).

Definition label_truth (A : Formula V)
  : Hyp L A → ∀ i : LabelPoset,
    Hyp (label_at W i) A ↔ kripke LabelValuation A i.
Proof.
  induction A as [p| | |A a B b|A a B b|A a B b]; intros k i;
    pose proof (sat _ (label_in W i) _ k) as h;
    pose proof (cl _ k) as parts.
  - split; exact (λ p, p).
  - exact ((λ _, tt), (λ _, h)).
  - split; [exact h|intros []].
  - destruct parts as [j l]. split.
    + intro u. destruct (fst h u) as [x y].
      exact (fst (a j i) x, fst (b l i) y).
    + intros [x y]. exact (snd h (snd (a j i) x, snd (b l i) y)).
  - destruct parts as [j l]. split.
    + intro u. destruct (fst h u) as [x|y].
      * left. exact (fst (a j i) x).
      * right. exact (fst (b l i) y).
    + intros [x|y]; apply (snd h).
      * left. exact (snd (a j i) x).
      * right. exact (snd (b l i) y).
  - destruct parts as [j l]. split.
    + intros u z e x. apply (fst (b l z)).
      apply (fst (sat _ (label_in W z) _ k)).
      * exact (e _ u).
      * exact (snd (a j z) x).
    + intro f. destruct (snd h) as [p|[Δ [t [r n]]]].
      * exact p.
      * destruct (label_index W Δ t) as [z q]. destruct q.
        destruct (n (snd (b l z)
          (f z (λ _ s, r _ (inr s))
            (fst (a j z) (r A (inl here)))))).
Defined.

End Worlds.

(** ** Deciding a Sequent

    The negative result retains the actual finite labels and a
    distinguished position. Inclusion and atomic membership are
    decidable, so the model can be checked independently. *)

(** ** 判定相继式

    否定分支保留实际的有限标签列表及指定位置。包含关系与原子
    隶属均可判定，因此可以独立复查模型。 *)

Section DecisionProcedure.
Context {V : Type} (d : ∀ p q : V, Decision (p = q)).

Definition label_check (W : list (list (Formula V)))
  := @kripke_sequent_check (LabelPoset W)
    (LabelPoset_HasFiniteCover W)
    (λ i j, inclusion_decision (formula_decision d)
      (label_at W i) (label_at W j))
    V (LabelValuation W)
    (λ p i, hyp_decision (formula_decision d) (label_at W i) (atom p)).

(** The positive branch is an ordinary natural deduction.
    The negative branch carries the model, a position and
    the evidence that it refutes this very sequent. *)

(** 肯定分支是自然演绎树。否定分支给出模型、位置和在该位置
    反驳原相继式的证据。 *)

Definition proof_or_countermodel (Γ : list (Formula V))
    (A : Formula V)
  : (Γ ⊢ᵢ A) ∨ (∃ W, ∃ i : LabelPoset W,
      is_countermodel (WorldSemantics (LabelValuation W)) i Γ A).
Proof.
  destruct (saturation_search d Γ A) as [p|[W [h [Δ [k [t n]]]]]].
  - left. exact p.
  - right. exists W.
    destruct (label_index W Δ k) as [i e]. destruct e. exists i.
    pose (u := label_truth W (subformula_closure_closed (A :: Γ)) h).
    pose (j := subformula_incl (A :: Γ)). split.
    + intros B b. exact (fst (u B (j B (inr b)) i) (t B b)).
    + intro p. exact (n (snd (u A (j A (inl here)) i) p)).
Defined.

Definition deriv_decision (Γ : list (Formula V)) (A : Formula V)
  : Decision (Γ ⊢ᵢ A).
Proof.
  destruct (proof_or_countermodel Γ A) as [p|[W [i [h n]]]].
  - left. exact p.
  - right. exact (λ p, n (kripke_deriv (LabelValuation W) p i h)).
Defined.

End DecisionProcedure.

(** * Finite Model Completeness

    Restrict pointed Kripke models to preorders equipped with
    a finite cover. We do not require decidable accessibility
    or decidable valuations for validity over this class. *)

(** * 有限模型完备性

    在带点克里普克模型中，取带有限覆盖的预序。对这类模型
    定义有效性时，无须假设可达关系或赋值可判定。 *)

Definition FiniteKripkeSemantics (V : Type)
  : Semantics (Formula V)
  := SemanticsOfPredicate
    (λ (m : ∃ P : Preorder,
         HasFiniteCover P * ((V → UpperSet P) * P)) A,
      let '(P; (_, (v, x))) := m in kripke (P := P) v A x).

Definition FiniteToKripke (V : Type)
  : ModelTranslation (FiniteKripkeSemantics V) (KripkeSemantics V).
Proof.
  unshelve refine (TranslationToPredicate _ _).
  - intros [P [c [v x]]]. exact (P; (v, x)).
  - intros [P [c [v x]]] A. reflexivity.
Defined.

(** ** Completeness by Translation

    Eliminate the countermodel branch by testing the given
    validity witness on that one model. Then use the model
    translations to pass to arbitrary preorders and spaces. *)

(** ** 沿模型翻译传递完备性

    将有效性见证应用于搜索得到的那个模型，就能排除反模型分支。
    再沿模型翻译将完备性传到一般预序和拓扑空间。 *)

Section Completeness.
Context {V : Type} (d : ∀ p q : V, Decision (p = q)).

Definition finite_model_property (Γ : list (Formula V))
    (A : Formula V)
  : (Γ ⊢ᵢ A) ∨ (∃ m, is_countermodel (FiniteKripkeSemantics V)
      m Γ A).
Proof.
  destruct (proof_or_countermodel d Γ A) as [p|[W [i c]]].
  - left. exact p.
  - right. exists ((LabelPoset W : Preorder);
      (LabelPoset_HasFiniteCover W, (LabelValuation W, i))).
    exact c.
Defined.

Definition finite_kripke_complete
  : is_complete (FiniteKripkeSemantics V) Deriv.
Proof.
  intros Γ A h.
  destruct (finite_model_property Γ A) as [p|[m [t n]]].
  - exact p.
  - destruct (n (h m t)).
Defined.

Definition kripke_complete
  : is_complete (KripkeSemantics V) Deriv
  := translation_complete (FiniteToKripke V) finite_kripke_complete.

Definition topological_complete
  : is_complete (TopSemantics V) Deriv
  := topological_complete_of_kripke kripke_complete.

Definition finite_kripke_sound
  : is_sound (FiniteKripkeSemantics V) Deriv
  := translation_sound (FiniteToKripke V) kripke_semantics_sound.

End Completeness.
