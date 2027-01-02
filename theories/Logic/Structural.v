From Cats Require Export
  Logic.Core.

#[local]
Open Scope list_scope.

(** * Structural Rules for Single-Conclusion Judgments

    A proof assignment replaces each occurrence of a premise
    by evidence in a common target context. It can distinguish
    two occurrences of the same formula. *)

(** * 单结论判断的结构规则

    证明赋值为每个前提位置指定一份目标上下文中的证据。
    同一公式出现两次时，可以分别给出不同的证据。 *)

Definition ProofAssignment {F : Type} (D : Consequence F)
    (Γ Δ : list F)
  := ∀ A, Hyp Γ A → D Δ A.

(** Each operation is available independently. In particular,
    a calculus can support renaming before cut is admissible.
    No equations on proofs are imposed here. *)

(** 各项操作独立提供。特别地，在证明切可容许之前，
    演算就可以支持重命名。这里不预设证明之间的等式。 *)

Minks.Mixin HasHypothesis {F : Type} (D : Consequence F)
  := { assume {Γ A} : Hyp Γ A → D Γ A }.

Minks.Mixin HasRenaming {F : Type} (D : Consequence F)
  := { rename_proof {Γ Δ A} : context_incl Γ Δ → D Γ A → D Δ A }.

Minks.Mixin HasSubstitution {F : Type} (D : Consequence F)
  :=
  { subst_proof {Γ Δ A} : ProofAssignment D Γ Δ → D Γ A → D Δ A
  }.

(** ** Acting on Positions

    Lifting fixes the new position and shifts every old image.
    Arbitrary position maps also allow dropping, swapping or
    identifying assumptions. *)

(** ** 作用于假设位置

    提升保持新增位置，把旧位置的像后移。允许任意位置映射时，
    还可以略过、交换或合并假设位置。 *)

Section Positions.
Context {F : Type} {Γ Δ : list F} {A B : F}.

Definition lift_rename (r : context_incl Γ Δ) (C : F)
  : context_incl (C :: Γ) (C :: Δ).
Proof.
  intros T [e|x].
  - exact (inl e).
  - exact (inr (r T x)).
Defined.

Definition newest {D : Consequence F} `{!HasHypothesis D}
  : D (A :: Γ) A
  := assume (Γ := A :: Γ) (inl here).

Context {D : Consequence F} `{!HasRenaming D}.

Definition weaken (p : D Γ A)
  : D (B :: Γ) A
  := rename_proof (Δ := B :: Γ) (λ _ x, inr x) p.

Definition exchange {C : F} (p : D (A :: B :: Γ) C)
  : D (B :: A :: Γ) C.
Proof.
  refine (rename_proof _ p). intros T [e|[e|x]].
  - exact (inr (inl e)).
  - exact (inl e).
  - exact (inr (inr x)).
Defined.

Definition contract (p : D (A :: A :: Γ) B)
  : D (A :: Γ) B.
Proof.
  refine (rename_proof _ p). intros T [e|x].
  - exact (inl e).
  - exact x.
Defined.

End Positions.

(** ** Assignments and Cut

    A single-premise cut only needs substitution. Retaining
    the other assumptions also needs the hypothesis rule. *)

(** ** 赋值与切

    解除唯一前提只需同时代换。若还要保留其余假设，
    则需要假设规则。 *)

Section Assignments.
Context {F : Type} {D : Consequence F} {Γ Δ : list F} {A B : F}.

Definition single_assignment (p : D Γ A)
  : ProofAssignment D (A :: nil) Γ.
Proof. intros T [e|[]]. destruct e. exact p. Defined.

Definition cut `{!HasSubstitution D}
    (p : D Γ A) (q : D (A :: nil) B)
  : D Γ B
  := subst_proof (single_assignment p) q.

Context `{!HasHypothesis D}.

Definition plug (p : D Γ A)
  : ProofAssignment D (A :: Γ) Γ.
Proof.
  intros T [e|x].
  - destruct e. exact p.
  - exact (assume x).
Defined.

Definition cut_head `{!HasSubstitution D}
    (p : D Γ A) (q : D (A :: Γ) B)
  : D Γ B
  := subst_proof (plug p) q.

(** Under a binder, keep the new assumption and weaken each
    proof assigned to an older one. *)

(** 进入绑定位置时，保留新假设，并弱化旧假设对应的证明。 *)

Definition lift_assignment `{!HasRenaming D}
    (s : ProofAssignment D Γ Δ) (C : F)
  : ProofAssignment D (C :: Γ) (C :: Δ).
Proof.
  intros T [e|x].
  - destruct e. exact newest.
  - exact (weaken (s T x)).
Defined.

(** Cutting across two contexts keeps all positions from the
    first context, followed by the remaining positions of
    the second. Substitution supplies the reindexing itself. *)

(** 跨两个上下文做切时，第一组假设保留在前，第二组剩下的
    假设排在其后。位置的调整也由同时代换给出。 *)

Definition cut_append `{!HasSubstitution D}
    (p : D Γ A) (q : D (A :: Δ) B)
  : D (Γ ++ Δ) B.
Proof.
  refine (subst_proof _ q). intros T [e|x].
  - destruct e.
    exact (subst_proof (λ U i, assume (hyp_left Γ Δ U i)) p).
  - exact (assume (hyp_right Γ Δ T x)).
Defined.

(** Any calculus with hypotheses and substitution also admits
    renaming. A direct traversal can compute more efficiently. *)

(** 具备假设和同时代换的演算也容许重命名。
    直接遍历推导树有时能更高效地计算。 *)

Definition RenamingOfSubstitution `{!HasSubstitution D}
  : HasRenaming D
  := {|rename_proof _ _ _ r p :=
         subst_proof (λ T x, assume (r T x)) p|}.

End Assignments.
