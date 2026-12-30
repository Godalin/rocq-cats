From Cats Require Export
  Logic.IPC.CCC.Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.

(** * Structural Rules

    Renaming and simultaneous substitution act on individual
    occurrences. Both operations leave a newly bound assumption
    in place and shift older positions. *)

(** * 结构规则

    重命名与同时代换逐个处理假设位置。两者都保留新绑定的
    假设，并将旧位置后移。 *)

Section Structural.
Universe b.
Context {V : Type@{b}}.

Definition Assignment (Γ Δ : list (Formula V))
  := ∀ A, Hyp@{b Set Set} Γ A → (Δ ⊢ᵢ A).

Definition lift_rename {Γ Δ : list (Formula V)}
    (r : ∀ A, Hyp Γ A → Hyp Δ A) (B : Formula V)
  : ∀ A, Hyp (B :: Γ) A → Hyp (B :: Δ) A.
Proof.
  intros A [e|x].
  - exact (inl e).
  - exact (inr (r A x)).
Defined.

Fixpoint rename {Γ Δ : list (Formula V)} {A}
    (r : ∀ T, Hyp Γ T → Hyp Δ T) (p : Γ ⊢ᵢ A)
  : Δ ⊢ᵢ A
  := match p with
     | hyp x => hyp (r _ x)
     | truth_i => truth_i
     | and_i q u => and_i (rename r q) (rename r u)
     | and_l q => and_l (rename r q)
     | and_r q => and_r (rename r q)
     | imp_i q => imp_i (rename (lift_rename r _) q)
     | imp_e q u => imp_e (rename r q) (rename r u)
     end.

Definition weaken {Γ A} (B : Formula V) (p : Γ ⊢ᵢ A)
  : B :: Γ ⊢ᵢ A
  := rename (Δ := B :: Γ) (λ _ x, inr x) p.

Definition lift_assignment {Γ Δ} (s : Assignment Γ Δ) (A : Formula V)
  : Assignment (A :: Γ) (A :: Δ).
Proof.
  intros T [u|x].
  - destruct u. exact newest.
  - exact (weaken A (s T x)).
Defined.

Fixpoint substitute {Γ Δ A} (s : Assignment Γ Δ) (p : Γ ⊢ᵢ A)
  : Δ ⊢ᵢ A
  := match p with
     | hyp x => s _ x
     | truth_i => truth_i
     | and_i q u => and_i (substitute s q) (substitute s u)
     | and_l q => and_l (substitute s q)
     | and_r q => and_r (substitute s q)
     | imp_i q => imp_i (substitute (lift_assignment s _) q)
     | imp_e q u => imp_e (substitute s q) (substitute s u)
     end.

(** Discharge one assumption, retaining or replacing its context. *)

(** 解除一个假设，保留或替换其余上下文。 *)

Definition plug {Γ A} (p : Γ ⊢ᵢ A)
  : Assignment (A :: Γ) Γ.
Proof.
  intros B [e|x]; [destruct e; exact p|exact (hyp x)].
Defined.

Definition singleton {Γ A} (p : Γ ⊢ᵢ A)
  : Assignment (A :: nil) Γ.
Proof.
  intros B [e|[]]. destruct e. exact p.
Defined.

Definition proof_cut {Γ A B} (p : ProofArrow A B) (q : Γ ⊢ᵢ A)
  : Γ ⊢ᵢ B
  := substitute (singleton q) p.

End Structural.

(** ** Substitution Laws

    Compare the assignments pointwise. The equations here
    hold on raw trees before imposing proof equality. *)

(** ** 代换律

    逐个位置比较代换。这些等式在引入证明等价之前就对
    原始推导树成立。 *)

Section Laws.
Context {V : Type}.

Lemma rename_comp {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → Hyp Δ B)
      (s : ∀ B, Hyp Δ B → Hyp Θ B)
      (t : ∀ B, Hyp Γ B → Hyp Θ B),
      (∀ B x, s B (r B x) = t B x) →
      rename s (rename r p) = rename t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite k; reflexivity.
Qed.

Lemma substitute_rename {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → Hyp Δ B)
      (s : ∀ B, Hyp Δ B → (Θ ⊢ᵢ B))
      (t : ∀ B, Hyp Γ B → (Θ ⊢ᵢ B)),
      (∀ B x, s B (r B x) = t B x) →
      substitute s (rename r p) = substitute t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite k; reflexivity.
Qed.

Lemma rename_substitute {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → (Δ ⊢ᵢ B))
      (s : ∀ B, Hyp Δ B → Hyp Θ B)
      (t : ∀ B, Hyp Γ B → (Θ ⊢ᵢ B)),
      (∀ B x, rename s (r B x) = t B x) →
      rename s (substitute r p) = substitute t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite <- k; unfold weaken;
    etransitivity; [apply rename_comp; intros; reflexivity|];
    symmetry; apply rename_comp; intros; reflexivity.
Qed.

Lemma substitute_comp {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → (Δ ⊢ᵢ B))
      (s : ∀ B, Hyp Δ B → (Θ ⊢ᵢ B))
      (t : ∀ B, Hyp Γ B → (Θ ⊢ᵢ B)),
      (∀ B x, substitute s (r B x) = t B x) →
      substitute s (substitute r p) = substitute t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite <- k; unfold weaken;
    etransitivity; [apply substitute_rename; intros; reflexivity|];
    symmetry; apply rename_substitute; intros; reflexivity.
Qed.

Lemma substitute_id {Γ A} (p : @Deriv V Γ A)
  : ∀ s, (∀ B (x : Hyp Γ B), s B x = hyp x) →
      substitute s p = p.
Proof.
  induction p; intros s k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite k; reflexivity.
Qed.

Lemma substitute_ext {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (s t : ∀ B, Hyp Γ B → (Δ ⊢ᵢ B)),
      (∀ B x, s B x = t B x) → substitute s p = substitute t p.
Proof.
  intros Δ s t h.
  transitivity (substitute s (substitute (λ B x, hyp x) p)).
  - f_equal. symmetry. apply substitute_id. reflexivity.
  - apply substitute_comp. exact h.
Qed.

End Laws.
