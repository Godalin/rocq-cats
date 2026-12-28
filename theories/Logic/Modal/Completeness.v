From Cats.Logic.Modal Require Export Tableau.

#[local]
Open Scope list_scope.
#[local]
Open Scope modal_scope.

(** * Finite Modal Completeness

    Use positions of stable rows as worlds. Positive boxes
    determine the edges, while missing boxes give witnesses
    for the converse direction of the truth lemma. *)

(** * 有限模态完备性

    以稳定行的位置为世界。正框确定可达边，缺失的框则给出
    真值引理反向证明所需的见证。 *)

Section RowModel.
Context {V : Type} {L : list (ModalFormula V)}
  (cl : modal_closed L) (s : ModalSystem) `{!HasBoxTableau s}
  (d : ∀ p q : V, Decision (p = q))
  (W : list (row L)) (st : stable s W).

Let at_row := label_at W.

Definition RowModel
  : KripkeModel V.
Proof.
  refine (MakeKripkeModel V (FinS (length W))
    {|access (i j : FinS (length W)) :=
        linked s (at_row i) (at_row j)
    ; access_proper := _
    |}
    {|holds p (i : FinS (length W)) := Hyp (at_row i).1 (m_atom p)
    ; holds_proper := _
    |}).
Defined.

Definition RowModel_IsModalFrame
  : IsModalFrame s RowModel.
Proof.
  constructor. intros A k.
  destruct (tableau_cases (s := s) A k) as [e|e]; destruct e.
  - apply (fst (singleton_frame RowModel TSchema)).
    apply (fst (t_correspondence RowModel)).
    constructor. intros i B b p. split.
    + exact (fst (st _ (label_in W i) _ b) k p).
    + exact (λ _, p).
  - apply (fst (singleton_frame RowModel FourSchema)).
    apply (fst (four_correspondence RowModel)).
    constructor. intros i j l f g B b p.
    exact (g B b (snd (f B b p) k)).
Defined.

Definition row_access_decision (i j : RowModel)
  : Decision (access i j).
Proof.
  destruct (requirements cl s d (at_row i) L (λ _ k, k))
    as [X [_ [_ e]]].
  refine (decision_iff _ (inclusion_decision
    (modal_formula_decision d) X (at_row j).1)).
  symmetry. exact (e (at_row j)).
Defined.

Definition FiniteRowModel
  : FiniteModalModel s V
  := FiniteModalModelOfKripkeModel s V RowModel
    RowModel_IsModalFrame (FinitePositionsCover _)
    {|access_decision := row_access_decision|}
    {|atom_decision (p : V) (i : RowModel) :=
        hyp_decision (modal_formula_decision d)
          (at_row i).1 (m_atom p)
    |}.

(** Membership agrees with forcing on the chosen fragment.
    A missing box is refuted at a position in the same list. *)

(** 在给定片段内，隶属与强迫等价。缺失的框能在同一列表的
    某个位置被反驳。 *)

Definition row_truth (A : ModalFormula V)
  : Hyp L A → ∀ i : RowModel,
    Hyp (at_row i).1 A ↔ modal_forces RowModel A i.
Proof.
  induction A as [p| |A a B b|A a]; intros k i.
  - reflexivity.
  - split; [exact (st _ (label_in W i) _ k)|intros []].
  - destruct (cl _ k) as [j l].
    destruct (st _ (label_in W i) _ k) as [f g]. split.
    + intros h x. exact (fst (b l i) (f h (snd (a j i) x))).
    + intros h. apply g. intro x.
      exact (snd (b l i) (h (fst (a j i) x))).
  - pose proof (cl _ k) as j. split.
    + intros h z edge. exact (fst (a j z) (fst (edge A k h))).
    + intro h. destruct (snd (st _ (label_in W i) _ k))
        as [p|[z [u [e n]]]].
      * exact p.
      * destruct (label_index W z u) as [l eq]. destruct eq.
        destruct (n (snd (a j l) (h l e))).
Defined.

End RowModel.

(** ** Proof or Finite Countermodel

    For systems supported by the tableau we require only
    decidable atom equality. The countermodel provides
    decisions for accessibility and atomic truth. *)

(** ** 证明或有限反模型

    对表算法所支持的系统，只要求原子相等可判定。反模型自身给出
    可达性和原子真值的判定。 *)

Section ModalCompleteness.
Context {V : Type} (d : ∀ p q : V, Decision (p = q))
  (s : ModalSystem) `{!HasBoxTableau s}.

Definition modal_proof_or_countermodel
    (Γ : list (ModalFormula V)) (A : ModalFormula V)
  : (Γ ⊢[s] A) ∨
    (∃ m, is_countermodel (FiniteModalSemantics s V) m Γ A).
Proof.
  destruct (modal_fragment (A :: Γ)) as [L [inc cl]].
  destruct (prune cl s d) as [W [cov st]].
  destruct (separate d cov Γ (λ B i, inc B (inr i)) A)
    as [p|[w [i [h n]]]].
  - left. exact p.
  - right. destruct (label_index W w i) as [k e]. destruct e.
    exists (FiniteRowModel cl s d W st; k).
    pose (t := row_truth cl s W st). split.
    + intros B b. exact (fst (t B (inc B (inr b)) k) (h B b)).
    + intro p. exact (n (snd (t A (inc A (inl here)) k) p)).
Defined.

Definition modal_deriv_decision (Γ : list (ModalFormula V))
    (A : ModalFormula V)
  : Decision (Γ ⊢[s] A).
Proof.
  destruct (modal_proof_or_countermodel Γ A) as [p|[m [h n]]].
  - left. exact p.
  - right. exact (λ p, n (finite_modal_sound Γ A p m h)).
Defined.

Definition finite_modal_complete
  : is_complete (FiniteModalSemantics s V) (ModalDeriv s).
Proof.
  intros Γ A h.
  destruct (modal_proof_or_countermodel Γ A) as [p|[m [t n]]].
  - exact p.
  - destruct (n (h m t)).
Defined.

Definition modal_complete
  : is_complete (ModalSemantics s V) (ModalDeriv s)
  := translation_complete (FiniteToModal s V) finite_modal_complete.

End ModalCompleteness.
