From Cats.Logic.IPC Require Export Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.

(** ** Structural Rules

    Renaming and substitution traverse the same tree. The
    assignment to assumptions must extend under implication
    introduction and under both branches of disjunction
    elimination. *)

(** ** 结构规则

    重命名和代入对推导树的遍历相同。在蕴含引入以及析取消去的
    两个分支中，需要把对假设的赋值延伸到新上下文。 *)

Section Structural.
Context {V : Type} {L : Formula V → Type}.

Definition newest {Γ : list (Formula V)} {A : Formula V}
  : A :: Γ ⊢ₚ[L] A
  := hyp (Γ := A :: Γ) (A := A) (inl here).

Definition map_deriv {J : Formula V → Type}
    (inc : ∀ A, J A → L A)
    (F : list (Formula V) → Formula V → Type)
    (use : ∀ Δ A, F Δ A → (Δ ⊢ₚ[L] A))
    (lift : ∀ Γ Δ A, (∀ B, Hyp Γ B → F Δ B) →
      ∀ B, Hyp (A :: Γ) B → F (A :: Δ) B)
    {Γ A} (d : Γ ⊢ₚ[J] A)
  : ∀ Δ, (∀ B, Hyp Γ B → F Δ B) → (Δ ⊢ₚ[L] A).
Proof.
  induction d; intros Δ ρ.
  - exact (use _ _ (ρ _ h)).
  - exact truth_i.
  - exact (false_e (IHd _ ρ)).
  - exact (and_i (IHd1 _ ρ) (IHd2 _ ρ)).
  - exact (and_l (IHd _ ρ)).
  - exact (and_r (IHd _ ρ)).
  - exact (or_l (IHd _ ρ)).
  - exact (or_r (IHd _ ρ)).
  - exact (or_e (IHd1 _ ρ)
      (IHd2 _ (lift _ _ _ ρ)) (IHd3 _ (lift _ _ _ ρ))).
  - exact (imp_i (IHd _ (lift _ _ _ ρ))).
  - exact (imp_e (IHd1 _ ρ) (IHd2 _ ρ)).
  - exact (extra (inc _ l)).
Defined.

Definition rename_with_axioms {J : Formula V → Type}
    (inc : ∀ A, J A → L A)
    {Γ Δ : list (Formula V)} {A}
    (ρ : ∀ B, Hyp Γ B → Hyp Δ B) (d : Γ ⊢ₚ[J] A)
  : Δ ⊢ₚ[L] A.
Proof.
  refine (map_deriv inc Hyp (λ _ _, hyp) _ d Δ ρ).
  intros G D B r C [e|i].
  - exact (inl e).
  - exact (inr (r C i)).
Defined.

Definition rename {Γ Δ : list (Formula V)} {A}
    (ρ : ∀ B, Hyp Γ B → Hyp Δ B) (d : Γ ⊢ₚ[L] A)
  : Δ ⊢ₚ[L] A
  := rename_with_axioms (λ _ a, a) ρ d.

Definition weaken {Γ : list (Formula V)} {A B}
    (d : Γ ⊢ₚ[L] A)
  : B :: Γ ⊢ₚ[L] A
  := rename (Δ := B :: Γ) (λ _ i, inr i) d.

Definition substitute {Γ Δ : list (Formula V)} {A}
    (σ : ∀ B, Hyp Γ B → (Δ ⊢ₚ[L] B)) (d : Γ ⊢ₚ[L] A)
  : Δ ⊢ₚ[L] A.
Proof.
  refine (map_deriv (λ _ a, a) (ND L) (λ _ _ p, p) _ d Δ σ).
  intros G D B s C [e|i].
  - destruct e. exact newest.
  - exact (weaken (s C i)).
Defined.

(** The same traversal embeds IPC in every extension. *)

(** 同一次推导树遍历也给出 IPC 到任意扩张的嵌入。 *)

Definition ipc_incl {Γ : list (Formula V)} {A} (p : Γ ⊢ᵢ A)
  : Γ ⊢ₚ[L] A.
Proof.
  refine (rename_with_axioms _ (λ _ i, i) p). intros B [].
Defined.

(** Discharge the sole assumption by a proof in any context. *)

(** 在任意上下文中用给定推导替换唯一的假设。 *)

Definition cut {Γ : list (Formula V)} {A B}
    (d : Γ ⊢ₚ[L] A) (p : A :: nil ⊢ₚ[L] B)
  : Γ ⊢ₚ[L] B.
Proof.
  refine (substitute _ p). intros C [e|[]].
  destruct e. exact d.
Defined.

End Structural.

(** ** Double Negation

    Even without a decision for [A], one can refute the
    negation of its excluded middle. *)

(** ** 双重否定

    即使不能判定 [A]，也能反驳其排中律的否定。 *)

Section Negation.
Context {V : Type}.

Definition double_neg_intro (A : Formula V)
  : ⊢ᵢ A ⇒ᵢ ¬ᵢ ¬ᵢ A
  := imp_i (imp_i (imp_e newest (weaken newest))).

Definition nn_excluded_middle (A : Formula V)
  : ⊢ᵢ ¬ᵢ ¬ᵢ (A ∨ᵢ ¬ᵢ A).
Proof.
  apply imp_i.
  refine (imp_e newest (or_r _)).
  exact (imp_i (imp_e (weaken newest) (or_l newest))).
Defined.

End Negation.
