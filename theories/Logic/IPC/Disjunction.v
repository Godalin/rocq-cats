From Cats.Logic.IPC Require Export Countermodel.
From Cats.Logic.Kripke Require Export Root.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.

(** * Disjunction Property

    A bounded morphism between preorders preserves and reflects
    IPC forcing once it does so for the atoms. The back condition
    is needed at implication. *)

(** * 析取性质

    若预序之间的有界态射保持并反映原子的强迫关系，它就对所有
    IPC 公式保持并反映强迫关系。蕴含情形要用反向提升条件。 *)

Section Invariance.
Context {P Q : Preorder} {V : Type}
  (v : V → UpperSet P) (w : V → UpperSet Q)
  (f : BoundedMorphism (PreorderFrame P) (PreorderFrame Q))
  (h : ∀ p x, v p x ↔ w p (f x)).

Definition kripke_preimage (A : Formula V)
  : ∀ x, kripke v A x ↔ kripke w A (f x).
Proof.
  induction A as [p| | |A a B b|A a B b|A a B b]; intro x.
  - exact (h p x).
  - reflexivity.
  - reflexivity.
  - split; intros [i j].
    + exact (fst (a x) i, fst (b x) j).
    + exact (snd (a x) i, snd (b x) j).
  - split; intros [i|j].
    + left. exact (fst (a x) i).
    + right. exact (fst (b x) j).
    + left. exact (snd (a x) i).
    + right. exact (snd (b x) j).
  - split.
    + intros d z e t.
      destruct (access_back (f := f) e) as [y [i j]].
      apply (fst (kripke_proper w B _ _ j)), (fst (b y)).
      exact (d y i (snd (a y) (snd (kripke_proper w A _ _ j) t))).
    + intros d y e t. apply (snd (b y)).
      exact (d (f y) (access_forth (f := f) e) (fst (a y) t)).
Defined.

End Invariance.

(** Refutations of the two disjuncts, even in different
    models, yield a single refutation at the new root.
    Persistence would send either disjunct to its own branch. *)

(** 即使两个析取支分别在不同模型中被反驳，也能在新根处
    同时反驳它们。由持久性，成立的析取支会传到它自己的分支。 *)

Definition refute_disjunction {V : Type} {A B : Formula V}
    {P Q : Preorder} (v : V → UpperSet P) (w : V → UpperSet Q)
    (x : P) (y : Q) (a : ¬ kripke v A x) (b : ¬ kripke w B y)
  : ¬ kripke (RootValuation P Q v w) (A ∨ᵢ B) (root P Q).
Proof.
  pose (u := RootValuation P Q v w).
  intros [p|q].
  - apply a, (snd (kripke_preimage v u (branch_l P Q)
      (λ _ _, (λ z, z, λ z, z)) A x)).
    exact (kripke_persistent u A (root P Q) (branch_l P Q x) tt p).
  - apply b, (snd (kripke_preimage w u (branch_r P Q)
      (λ _ _, (λ z, z, λ z, z)) B y)).
    exact (kripke_persistent u B (root P Q) (branch_r P Q y) tt q).
Defined.

(** Decide both disjuncts, retaining a proof of one of them.
    This is a rule for the empty context. *)

(** 判定两个析取支并保留其中一支的证明。此规则用于空上下文。 *)

Definition disjunction_property {V : Type}
    (d : ∀ p q : V, Decision (p = q)) {A B : Formula V}
    (h : ⊢ᵢ A ∨ᵢ B)
  : (⊢ᵢ A) ∨ (⊢ᵢ B).
Proof.
  destruct (proof_or_countermodel d nil A) as [a|[W [x [_ n]]]].
  - left. exact a.
  - destruct (proof_or_countermodel d nil B) as [b|[Z [y [_ m]]]].
    + right. exact b.
    + destruct (refute_disjunction (A := A) (B := B)
        (LabelValuation W) (LabelValuation Z) x y n m
        (kripke_sound _ h _)).
Defined.
