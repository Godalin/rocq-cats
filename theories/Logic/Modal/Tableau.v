From Cats.Logic.Modal Require Export Frame.

#[local]
Open Scope list_scope.
#[local]
Open Scope modal_scope.

(** * Scope of the Box Tableau

    Search needs decisions for T and 4 and a certificate
    that these exhaust the extra schemes. The certificate
    composes under union. Soundness has no such restriction. *)

(** * 模态表的适用范围

    搜索需要判定 T 和 4 是否在系统中，并要求它们穷尽附加模式。
    两个系统的证据可以合成并集上的证据。可靠性没有这项限制。 *)

Minks.Mixin HasBoxTableau (s : ModalSystem)
  :=
  { t_decision : Decision (s TSchema)
  ; four_decision : Decision (s FourSchema)
  ; tableau_cases : ∀ A, s A → Here TSchema A ∨ Here FourSchema A
  }.

Arguments t_decision _ {_}.
Arguments four_decision _ {_}.
Arguments tableau_cases {_ _} _ _.

#[global]
Instance K_HasBoxTableau
  : HasBoxTableau K.
Proof.
  constructor; [right; intros []|right; intros []|intros A []].
Defined.

#[global]
Instance T_HasBoxTableau
  : HasBoxTableau T.
Proof.
  constructor.
  - left. exact here.
  - right. intro h. inversion h.
  - exact (λ _ i, inl i).
Defined.

#[global]
Instance K4_HasBoxTableau
  : HasBoxTableau K4.
Proof.
  constructor.
  - right. intro h. inversion h.
  - left. exact here.
  - exact (λ _ i, inr i).
Defined.

Definition scheme_union_decision {P Q : Type}
    (d : Decision P) (e : Decision Q)
  : Decision (P ∨ Q).
Proof.
  destruct d as [p|n]; [left; left; exact p|].
  destruct e as [q|m]; [left; right; exact q|].
  right. intros [p|q]; [exact (n p)|exact (m q)].
Defined.

#[global]
Instance modal_union_HasBoxTableau (s t : ModalSystem)
    `{!HasBoxTableau s} `{!HasBoxTableau t}
  : HasBoxTableau (modal_union s t).
Proof.
  constructor.
  - exact (scheme_union_decision (t_decision s) (t_decision t)).
  - exact (scheme_union_decision
      (four_decision s) (four_decision t)).
  - intros A [i|i].
    + exact (tableau_cases (s := s) A i).
    + exact (tableau_cases (s := t) A i).
Defined.

(** * Finite Modal Tableaux

    Fix the subformulas of a sequent. A row records one
    classical choice for each formula. We retain enough
    rows to justify a proof by cases, deleting a row only
    with a derivation of absurdity from its assumptions. *)

(** * 有限模态表

    固定相继式的子公式。每一行对各公式作出经典选择。
    保留的行须足以支持分类讨论，只有从某行的假设推出矛盾后，
    才能删除该行。 *)

Section Fragment.
Context {V : Type}.

Definition modal_formula_decision
    (d : ∀ p q : V, Decision (p = q)) (A B : ModalFormula V)
  : Decision (A = B).
Proof.
  apply decision_of_sumbool. decide equality.
  apply decision_to_sumbool, d.
Defined.

Definition modal_parts (L : list (ModalFormula V))
    (A : ModalFormula V)
  : Type
  := match A with
     | B ⇒ₘ C => Hyp L B ∧ Hyp L C
     | □ₘ B => Hyp L B
     | _ => unit
     end.

Definition modal_closed (L : list (ModalFormula V))
  := ∀ A, Hyp L A → modal_parts L A.

Fixpoint modal_subformulas (A : ModalFormula V)
  : list (ModalFormula V)
  := A :: match A with
          | B ⇒ₘ C => modal_subformulas B ++ modal_subformulas C
          | □ₘ B => modal_subformulas B
          | _ => nil
          end.

Definition modal_self (A : ModalFormula V)
  : Hyp (modal_subformulas A) A.
Proof. destruct A; left; exact here. Defined.

Definition modal_subformulas_closed (L : list (ModalFormula V))
    (A : ModalFormula V)
  : context_incl (modal_subformulas A) L →
    ∀ B, Hyp (modal_subformulas A) B → modal_parts L B.
Proof.
  induction A as [p| |A a B b|A a]; intros h C [e|i].
  - destruct e. exact tt.
  - destruct i.
  - destruct e. exact tt.
  - destruct i.
  - destruct e. split; apply h; right.
    + apply hyp_left, modal_self.
    + apply hyp_right, modal_self.
  - destruct (hyp_split _ _ _ i) as [j|j].
    + refine (a _ _ j). intros D k. apply h. right.
      exact (hyp_left _ _ D k).
    + refine (b _ _ j). intros D k. apply h. right.
      exact (hyp_right _ _ D k).
  - destruct e. apply h. right. apply modal_self.
  - exact (a (λ D k, h D (inr k)) C i).
Defined.

(** Build a closed list for a finite context, retaining the
    inclusion even if a formula occurs more than once. *)

(** 为有限上下文构造封闭列表。即使公式重复，也保留包含映射。 *)

Definition modal_fragment (Γ : list (ModalFormula V))
  : ∃ L, context_incl Γ L ∧ modal_closed L.
Proof.
  induction Γ as [|A Γ ih].
  - exists nil. split; intros B i; destruct i.
  - destruct ih as [L [i cl]].
    exists (modal_subformulas A ++ L). split.
    + intros B [e|k].
      * destruct e. apply hyp_left, modal_self.
      * apply hyp_right, i. exact k.
    + intros B j. destruct (hyp_split _ _ B j) as [k|k].
      * exact (modal_subformulas_closed _ A (hyp_left _ _) B k).
      * pose proof (cl B k) as h.
        destruct B; try exact tt.
        -- split; apply hyp_right; [exact (fst h)|exact (snd h)].
        -- apply hyp_right. exact h.
Defined.

End Fragment.

(** ** Signed Rows and Case Analysis

    Positive entries are hypotheses and negative entries
    are implications to falsity. Consistency is checked
    later. A row can initially contain both signs. *)

(** ** 带符号的行与分类讨论

    正项是公式本身，负项是到假的蕴含。初始行可能同时包含
    两个符号，一致性留给后续步骤检查。 *)

Section Rows.
Context {V : Type} (L : list (ModalFormula V)).
Let C := list (ModalFormula V).

Definition row
  := ∃ Γ : C, ∀ A, Hyp L A → Hyp Γ A ∨ Hyp Γ (¬ₘ A).

Definition covers_cases (s : ModalSystem) (W : list row)
  := ∀ (X : C) A,
    (∀ w : row, Hyp W w → (w.1 ++ X ⊢[s] A)) → (X ⊢[s] A).

Definition row_cases (s : ModalSystem) (R Γ : C)
  : (∀ A, Hyp L A → Hyp R A ∨ Hyp Γ A ∨ Hyp Γ (¬ₘ A)) →
    ∃ W : list row, ∀ (X : C) A,
      (∀ w : row, Hyp W w → (w.1 ++ X ⊢[s] A)) →
      (Γ ++ X ⊢[s] A).
Proof.
  revert Γ. induction R as [|B R ih]; intros Γ cover.
  - assert (t : ∀ A, Hyp L A → Hyp Γ A ∨ Hyp Γ (¬ₘ A)).
    { intros A k. destruct (cover A k) as [[]|p]. exact p. }
    exists ((Γ; t) :: nil). intros X A h. exact (h _ (inl here)).
  - assert (pos : ∀ A, Hyp L A → Hyp R A ∨
        Hyp (B :: Γ) A ∨ Hyp (B :: Γ) (¬ₘ A)).
    { intros A i. destruct (cover A i) as [[e|k]|[k|k]].
      - exact (inr (inl (inl e))).
      - exact (inl k).
      - exact (inr (inl (inr k))).
      - exact (inr (inr (inr k))). }
    assert (neg : ∀ A, Hyp L A → Hyp R A ∨
        Hyp ((¬ₘ B) :: Γ) A ∨ Hyp ((¬ₘ B) :: Γ) (¬ₘ A)).
    { intros A i. destruct (cover A i) as [[e|k]|[k|k]].
      - destruct e. exact (inr (inr (inl here))).
      - exact (inl k).
      - exact (inr (inl (inr k))).
      - exact (inr (inr (inr k))). }
    destruct (ih _ pos) as [Y p], (ih _ neg) as [Z q].
    exists (Y ++ Z). intros X A h. apply (m_cases (A := B)).
    + exact (p X A (λ w i, h w (hyp_left Y Z w i))).
    + exact (q X A (λ w i, h w (hyp_right Y Z w i))).
Defined.

(** Branch just once per distinct subformula. Repeated
    occurrences reuse the same decision in every row. *)

(** 每个不同的子公式只分支一次。每行对重复出现的子公式
    复用同一个决定。 *)

Definition case_support (d : ∀ p q : V, Decision (p = q))
    (R : C)
  : ∃ X, context_incl R X ∧ context_incl X R.
Proof.
  induction R as [|A R ih].
  - exists nil. split; intros B i; exact i.
  - destruct ih as [X [f g]].
    destruct (hyp_decision (modal_formula_decision d) X A) as [i|n].
    + exists X. split.
      * intros B [e|k]; [destruct e; exact i|exact (f B k)].
      * exact (λ B k, inr (g B k)).
    + exists (A :: X). split; intros B [e|k].
      * exact (inl e).
      * exact (inr (f B k)).
      * exact (inl e).
      * exact (inr (g B k)).
Defined.

Definition all_rows (s : ModalSystem)
    (d : ∀ p q : V, Decision (p = q))
  : ∃ W, covers_cases s W.
Proof.
  destruct (case_support d L) as [X [f _]].
  exact (row_cases s X nil (λ B k, inl (f B k))).
Defined.

Definition row_neg (w : row) {A} (i : Hyp L A) (n : ¬ Hyp w.1 A)
  : Hyp w.1 (¬ₘ A).
Proof.
  destruct (w.2 A i) as [h|h]; [destruct (n h)|exact h].
Defined.

(** A demand on a successor consists of the contents of
    positive boxes, and with scheme 4 the boxes themselves. *)

(** 后继须满足所有正框的内容。若有模式 4，框本身也要保留。 *)

Definition linked (s : ModalSystem) (w z : row)
  := ∀ B, Hyp L (□ₘ B) → Hyp w.1 (□ₘ B) →
    Hyp z.1 B ∧ (s FourSchema → Hyp z.1 (□ₘ B)).

End Rows.

Arguments row_neg {_ _} _ {_} _ _.
Arguments linked {_ _} _ _ _.

(** ** Computing Successor Requirements

    Each required formula belongs to the fragment and has
    a boxed proof in the source row. This lets a failed
    successor search use the box rule with precisely those
    premises. *)

(** ** 计算后继要求

    每条要求都属于当前片段，并在源行有加框的证明。因此若找不到
    所需的后继，就能恰好使用这些前提应用必然规则。 *)

Section Requirements.
Context {V : Type} {L : list (ModalFormula V)}
  (cl : modal_closed L) (s : ModalSystem) `{!HasBoxTableau s}
  (d : ∀ p q : V, Decision (p = q)) (w : row L).

Let test := hyp_decision (modal_formula_decision d) w.1.

Definition required (B : ModalFormula V)
  := match four_decision s with
     | inl _ => B :: (□ₘ B) :: nil
     | _ => B :: nil
     end.

Definition required_incl {B : ModalFormula V}
    (i : Hyp L (□ₘ B))
  : context_incl (required B) L.
Proof.
  pose proof (cl _ i) as j.
  unfold required. destruct (four_decision s) as [a|n];
    intros D [e|k];
    try solve [destruct e; exact j];
    try solve [destruct k].
  destruct k as [e|[]]. destruct e. exact i.
Defined.

Definition required_proof {B : ModalFormula V}
    (p : Hyp w.1 (□ₘ B))
  : ∀ D, Hyp (required B) D → (w.1 ⊢[s] □ₘ D).
Proof.
  unfold required. destruct (four_decision s) as [a|n];
    intros D [e|k];
    try solve [destruct e; exact (m_hyp p) | destruct k].
  destruct k as [e|[]]. destruct e.
  exact (m_four a (m_hyp p)).
Defined.

Definition required_iff (B : ModalFormula V) (z : row L)
  : context_incl (required B) z.1 ↔
    (Hyp z.1 B ∧ (s FourSchema → Hyp z.1 (□ₘ B))).
Proof.
  unfold required. destruct (four_decision s) as [a|n]; split.
  - intro h. exact (h B (inl here), λ _, h _ (inr (inl here))).
  - intros [p q] D [e|[e|[]]]; destruct e; [exact p|exact (q a)].
  - intro h. split; [exact (h B (inl here))|].
    intro b. destruct (n b).
  - intros [p _] D [e|[]]. destruct e. exact p.
Defined.

Definition requirements (R : list (ModalFormula V))
  : context_incl R L →
    ∃ X, context_incl X L ∧
      (∀ D, Hyp X D → (w.1 ⊢[s] □ₘ D)) ∧
      (∀ z : row L, context_incl X z.1 ↔
        (∀ B, Hyp R (□ₘ B) → Hyp w.1 (□ₘ B) →
          Hyp z.1 B ∧ (s FourSchema → Hyp z.1 (□ₘ B)))).
Proof.
  induction R as [|A R ih]; intro inc.
  - exists nil. split; [intros D []|]. split; [intros D []|].
    intro z. split; intros _ D [].
  - destruct (ih (λ D k, inc D (inr k))) as [X [i [p e]]].
    assert (skip : (∀ B, Here A (□ₘ B) → ¬ Hyp w.1 (□ₘ B)) →
      ∀ z : row L, context_incl X z.1 ↔
        (∀ B, Hyp (A :: R) (□ₘ B) → Hyp w.1 (□ₘ B) →
          Hyp z.1 B ∧ (s FourSchema → Hyp z.1 (□ₘ B)))).
    { intros n z. split.
      - intros f B [j|j] b.
        + destruct (n B j b).
        + exact (fst (e z) f B j b).
      - intro f. exact (snd (e z) (λ B j, f B (inr j))). }
    destruct A as [a| |B C|B].
    all: try solve [exists X; split; [exact i|]; split; [exact p|];
      apply skip; intros D k; inversion k].
    destruct (test (□ₘ B)) as [b|n].
    + exists (required B ++ X). split.
      * intros D k. destruct (hyp_split _ _ _ k) as [j|j].
        -- exact (required_incl (B := B) (inc _ (inl here)) D j).
        -- exact (i D j).
      * split.
        -- intros D k. destruct (hyp_split _ _ _ k) as [j|j].
           ++ exact (required_proof b D j).
           ++ exact (p D j).
        -- intro z. split.
           ++ intros f D [j|j] h.
              ** inversion j; subst. apply (fst (required_iff _ z)).
                 exact (λ E k, f _ (hyp_left _ _ E k)).
              ** refine (fst (e z) _ D j h).
                 exact (λ E k, f _ (hyp_right _ _ E k)).
           ++ intros f D k. destruct (hyp_split _ _ _ k) as [j|j].
              ** exact (snd (required_iff B z)
                   (f B (inl here) b) D j).
              ** exact (snd (e z) (λ E l, f E (inr l)) D j).
    + exists X. split; [exact i|]. split; [exact p|].
      apply skip. intros D j. inversion j; subst. exact n.
Defined.

End Requirements.

(** ** Separation by a Row

    A failed search for a row satisfying the premises
    and omitting the conclusion yields a proof by cases. *)

(** ** 用行分离

    若找不到满足前提且缺少结论的行，就由分类讨论得到证明。 *)

Definition scan_rows {F : Type} (W : list F) (P Q : F → Type)
  : (∀ w, Hyp W w → P w ∨ Q w) →
    (∀ w, Hyp W w → P w) ∨ (∃ w, Hyp W w ∧ Q w).
Proof.
  induction W as [|w W ih]; intro test.
  - left. intros z [].
  - destruct (test w (inl here)) as [p|q].
    + destruct (ih (λ z i, test z (inr i))) as [h|[z [i k]]].
      * left. intros z [e|i]; [destruct e; exact p|exact (h z i)].
      * right. exists z. exact (inr i, k).
    + right. exists w. exact (inl here, q).
Defined.

(** In each row either the conclusion occurs or a missing
    premise leads to absurdity, unless this row separates
    the sequent. *)

(** 逐行检查。若某行不分离相继式，则该行已有结论，或能
    利用缺失的前提推出矛盾。 *)

Section Separation.
Context {V : Type} {L : list (ModalFormula V)}
  {s : ModalSystem} (d : ∀ p q : V, Decision (p = q))
  {W : list (row L)} (cov : covers_cases L s W).

Definition separate (X : list (ModalFormula V))
    (inc : context_incl X L) (A : ModalFormula V)
  : (X ⊢[s] A) ∨
    (∃ z, Hyp W z ∧ context_incl X z.1 ∧ ¬ Hyp z.1 A).
Proof.
  assert (h : ∀ z : row L, Hyp W z →
      (z.1 ++ X ⊢[s] A) ∨ (context_incl X z.1 ∧ ¬ Hyp z.1 A)).
  { intros z _.
    pose (t := hyp_decision (modal_formula_decision d) z.1).
    destruct (t A) as [j|n].
    - left. apply m_hyp, hyp_left. exact j.
    - destruct (scan_rows X (Hyp z.1) (λ B, ¬ Hyp z.1 B)
          (λ B _, t B)) as [i|[B [i m]]].
      + right. exact (i, n).
      + left. apply m_absurd. refine (m_mp (A := B) _ _).
        * apply m_hyp, hyp_left. exact (row_neg z (inc B i) m).
        * apply m_hyp, hyp_right. exact i. }
  destruct (scan_rows W _ _ h) as [p|q].
  - left. exact (cov X A p).
  - right. exact q.
Defined.

End Separation.

(** ** Local Truth Conditions

    Positive boxes force their contents at reflexive worlds.
    A missing box needs an actual successor omitting its body. *)

(** ** 局部真值条件

    在自反世界中，正框要求其内容成立。缺少一个框时，
    须找到一个不含其内容的后继。 *)

Section LocalTruth.
Context {V : Type} {L : list (ModalFormula V)}
  (s : ModalSystem) (W : list (row L)).

Definition row_clause (w : row L) (A : ModalFormula V)
  : Type
  := match A with
     | m_atom _ => unit
     | ⊥ₘ => ¬ Hyp w.1 ⊥ₘ
     | B ⇒ₘ D => Hyp w.1 A ↔ (Hyp w.1 B → Hyp w.1 D)
     | □ₘ B =>
       (s TSchema → Hyp w.1 A → Hyp w.1 B) ∧
       (Hyp w.1 A ∨ ∃ z, Hyp W z ∧ linked s w z ∧ ¬ Hyp z.1 B)
     end.

Definition stable
  := ∀ w, Hyp W w → ∀ A, Hyp L A → row_clause w A.

Definition row_conflict (w : row L) {B}
    (i : Hyp L B) (n : ¬ Hyp w.1 B) (p : w.1 ⊢[s] B)
  : w.1 ⊢[s] ⊥ₘ
  := m_mp (m_hyp (row_neg w i n)) p.

End LocalTruth.

(** ** Checking and Pruning

    If all potential successors force the body of a missing
    box, lift the separating proof to contradict the row.
    Recheck the remaining rows after every deletion. *)

(** ** 检查与剪枝

    若所有候选后继都迫使缺失框的内容成立，就提升分离证明，
    从该行推出矛盾。每次删除后重新检查剩余的行。 *)

Section Pruning.
Context {V : Type} {L : list (ModalFormula V)}
  (cl : modal_closed L) (s : ModalSystem) `{!HasBoxTableau s}
  (d : ∀ p q : V, Decision (p = q)).

Definition row_check (W : list (row L)) (cov : covers_cases L s W)
    (w : row L) (A : ModalFormula V) (i : Hyp L A)
  : row_clause s W w A ∨ (w.1 ⊢[s] ⊥ₘ).
Proof.
  pose (t := hyp_decision (modal_formula_decision d) w.1).
  pose proof (cl A i) as parts.
  destruct A as [p| |B D|B].
  - left. exact tt.
  - destruct (t ⊥ₘ) as [k|k].
    + right. exact (m_hyp k).
    + left. exact k.
  - destruct parts as [b j].
    destruct (t (B ⇒ₘ D)) as [h|n].
    + destruct (t D) as [k|m].
      * left. split; [exact (λ _ _, k)|exact (λ _, h)].
      * destruct (t B) as [k|u].
        -- right. apply (row_conflict s w j m).
           exact (m_mp (m_hyp h) (m_hyp k)).
        -- left. split; [intros _ k; destruct (u k)|exact (λ _, h)].
    + destruct (t D) as [k|m].
      * right. apply (row_conflict s w i n), m_intro, m_hyp.
        right. exact k.
      * destruct (t B) as [k|u].
        -- left. split.
           ++ intro h. destruct (n h).
           ++ intro f. destruct (m (f k)).
        -- right. apply (row_conflict s w i n), m_intro, m_absurd.
           refine (m_mp (A := B) _ m_newest).
           apply m_hyp. right. exact (row_neg w b u).
  - destruct (t (□ₘ B)) as [h|n].
    + destruct (t_decision s) as [r|u].
      * destruct (t B) as [k|m].
        -- left. exact ((λ _ _, k), inl h).
        -- right. apply (row_conflict s w parts m).
           exact (m_t r (m_hyp h)).
      * left. split; [intro r; destruct (u r)|exact (inl h)].
    + destruct (requirements cl s d w L (λ _ k, k))
        as [X [inc [lift e]]].
      destruct (separate d cov X inc B) as [p|[z [k [j m]]]].
      * right. apply (row_conflict s w i n).
        exact (m_lift p lift).
      * left. split; [intros _ h; destruct (n h)|].
        right. exists z. exact (k, (fst (e z) j, m)).
Defined.

Definition check_rows (W : list (row L)) (cov : covers_cases L s W)
  : stable s W ∨ (∃ w, Hyp W w ∧ (w.1 ⊢[s] ⊥ₘ)).
Proof.
  apply (scan_rows W (λ w, ∀ A, Hyp L A → row_clause s W w A)
    (λ w, w.1 ⊢[s] ⊥ₘ)).
  intros w _. destruct (scan_rows L (row_clause s W w)
    (λ _, w.1 ⊢[s] ⊥ₘ) (row_check W cov w)) as [h|[A [_ p]]].
  - left. exact h.
  - right. exact p.
Defined.

(** The number of remaining rows bounds the recursion.
    Removing an inconsistent row preserves case coverage
    for every sequent, including later successor queries. *)

(** 用剩余行数限制递归。删去矛盾行后，对所有相继式仍能作
    穷尽的分类讨论，包括后继搜索产生的新问题。 *)

Definition prune_bound (n : nat)
  : ∀ W : list (row L), length W = n → covers_cases L s W →
    ∃ Z, covers_cases L s Z ∧ stable s Z.
Proof.
  induction n as [|n ih]; intros W l cov.
  - destruct W; [|discriminate].
    exists nil. split; [exact cov|intros w []].
  - destruct (check_rows W cov) as [h|[w [i bad]]].
    + exists W. exact (cov, h).
    + destruct (take_position W w i) as [Z [e inc]].
      apply (ih Z).
      * rewrite l in e. exact (f_equal pred (eq_sym e)).
      * intros X A f. apply cov. intros z k.
        destruct (inc z k) as [j|j].
        -- destruct j. apply m_absurd.
           exact (m_rename bad _ (hyp_left _ _)).
        -- exact (f z j).
Defined.

Definition prune
  : ∃ W : list (row L), covers_cases L s W ∧ stable s W.
Proof.
  destruct (all_rows L s d) as [W h].
  exact (prune_bound _ W eq_refl h).
Defined.

End Pruning.
