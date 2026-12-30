From Cats Require Export
  Logic.IPC.Deduction.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** * Substitution Laws for Natural Deduction

    Each law holds on raw trees in every extension of IPC.
    Compare assignments at each occurrence, including the
    two independently bound branches of case analysis. *)

(** * 自然演绎的代换律

    这些等式对任意 IPC 扩张中的原始推导树成立。
    逐个比较假设位置，分别处理析取消去的两个分支。 *)

Section Structural.
Context {V : Type} {L : Formula V → Type}.

Lemma rename_comp {Γ A} (p : Γ ⊢ₚ[L] A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → Hyp Δ B)
      (s : ∀ B, Hyp Δ B → Hyp Θ B)
      (t : ∀ B, Hyp Γ B → Hyp Θ B),
      (∀ B x, s B (r B x) = t B x) →
      rename s (rename r p) = rename t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2|apply IHp3];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite k; reflexivity.
Qed.

Lemma substitute_rename {Γ A} (p : Γ ⊢ₚ[L] A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → Hyp Δ B)
      (s : ∀ B, Hyp Δ B → (Θ ⊢ₚ[L] B))
      (t : ∀ B, Hyp Γ B → (Θ ⊢ₚ[L] B)),
      (∀ B x, s B (r B x) = t B x) →
      substitute s (rename r p) = substitute t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2|apply IHp3];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite k; reflexivity.
Qed.

Lemma rename_substitute {Γ A} (p : Γ ⊢ₚ[L] A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → (Δ ⊢ₚ[L] B))
      (s : ∀ B, Hyp Δ B → Hyp Θ B)
      (t : ∀ B, Hyp Γ B → (Θ ⊢ₚ[L] B)),
      (∀ B x, rename s (r B x) = t B x) →
      rename s (substitute r p) = substitute t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2|apply IHp3];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite <- k; unfold weaken;
    etransitivity; [apply rename_comp; intros; reflexivity|];
    symmetry; apply rename_comp; intros; reflexivity.
Qed.

Lemma substitute_comp {Γ A} (p : Γ ⊢ₚ[L] A)
  : ∀ Δ Θ (r : ∀ B, Hyp Γ B → (Δ ⊢ₚ[L] B))
      (s : ∀ B, Hyp Δ B → (Θ ⊢ₚ[L] B))
      (t : ∀ B, Hyp Γ B → (Θ ⊢ₚ[L] B)),
      (∀ B x, substitute s (r B x) = t B x) →
      substitute s (substitute r p) = substitute t p.
Proof.
  induction p; intros Δ Θ r s t k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2|apply IHp3];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite <- k; unfold weaken;
    etransitivity; [apply substitute_rename; intros; reflexivity|];
    symmetry; apply rename_substitute; intros; reflexivity.
Qed.

Lemma substitute_id {Γ A} (p : Γ ⊢ₚ[L] A)
  : ∀ s, (∀ B (x : Hyp Γ B), s B x = hyp x) →
      substitute s p = p.
Proof.
  induction p; intros s k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2|apply IHp3];
    try exact k.
  all: intros U [e|x]; [destruct e; reflexivity|].
  all: cbn; rewrite k; reflexivity.
Qed.

Lemma substitute_ext {Γ A} (p : Γ ⊢ₚ[L] A)
  : ∀ Δ (s t : ∀ B, Hyp Γ B → (Δ ⊢ₚ[L] B)),
      (∀ B x, s B x = t B x) → substitute s p = substitute t p.
Proof.
  intros Δ s t h.
  transitivity (substitute s (substitute (λ B x, hyp x) p)).
  - f_equal. symmetry. apply substitute_id. reflexivity.
  - apply substitute_comp. exact h.
Qed.

End Structural.
