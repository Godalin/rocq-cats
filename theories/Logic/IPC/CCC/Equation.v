From Cats Require Export
  Logic.IPC.CCC.Substitution.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.

(** * Equality of Derivations

    Generate equality by the introduction and elimination
    laws, congruence and simultaneous substitution. The
    outer formula is supplied by the sequent. *)

(** * 推导相等

    由引入与消去律、同余和同时代换生成相等关系。
    外层公式由相继式指定。 *)

Inductive ProofEq@{b e +} {V : Type@{b}}
    : ∀ {Γ : list (Formula@{b} V)} {A},
      (Γ ⊢ᵢ A) → (Γ ⊢ᵢ A) → Type@{e} :=
  | pe_refl {Γ A} (p : Deriv Γ A) : ProofEq p p
  | pe_sym {Γ A} {p q : Deriv Γ A} :
      ProofEq p q → ProofEq q p
  | pe_trans {Γ A} {p q r : Deriv Γ A} :
      ProofEq p q → ProofEq q r → ProofEq p r
  | pe_sub {Γ Δ A} {p q : Deriv Γ A} {s t : Assignment Γ Δ} :
      ProofEq p q → (∀ B x, ProofEq (s B x) (t B x)) →
      ProofEq (substitute s p) (substitute t q)
  | pe_truth {Γ} (p : Deriv Γ ⊤ᵢ) : ProofEq p truth_i
  | pe_and {Γ A B} {p q : Deriv Γ A} {r s : Deriv Γ B} :
      ProofEq p q → ProofEq r s →
      ProofEq (and_i p r) (and_i q s)
  | pe_left {Γ A B}
      {p q : Deriv Γ (A ∧ᵢ B)} :
      ProofEq p q → ProofEq (and_l p) (and_l q)
  | pe_right {Γ A B}
      {p q : Deriv Γ (A ∧ᵢ B)} :
      ProofEq p q → ProofEq (and_r p) (and_r q)
  | pe_intro {Γ A B} {p q : Deriv (A :: Γ) B} :
      ProofEq p q → ProofEq (imp_i p) (imp_i q)
  | pe_elim {Γ A B}
      {p q : Deriv Γ (A ⇒ᵢ B)} {r s : Deriv Γ A} :
      ProofEq p q → ProofEq r s →
      ProofEq (imp_e p r) (imp_e q s)
  | pe_and_β1 {Γ A B}
      (p : Deriv Γ A) (q : Deriv Γ B) :
      ProofEq (and_l (and_i p q)) p
  | pe_and_β2 {Γ A B}
      (p : Deriv Γ A) (q : Deriv Γ B) :
      ProofEq (and_r (and_i p q)) q
  | pe_and_η {Γ A B}
      (p : Deriv Γ (A ∧ᵢ B)) :
      ProofEq (and_i (and_l p) (and_r p)) p
  | pe_imp_β {Γ A B}
      (p : Deriv (A :: Γ) B) (q : Deriv Γ A) :
      ProofEq (imp_e (imp_i p) q) (substitute (plug q) p)
  | pe_imp_η {Γ A B}
      (p : Deriv Γ (A ⇒ᵢ B)) :
      ProofEq (imp_i (imp_e (weaken A p) newest)) p.

(** ** Structural Equations

    Composition of substitutions is reduced to pointwise
    proof equations. *)

(** ** 结构等式

    代换复合归结为逐位置的证明等式。 *)

Section Structural.
Universes b e.
Context {V : Type@{b}}.

Lemma pe_tree {Γ A} {p q : @Deriv V Γ A} (h : p = q)
  : ProofEq@{b e} p q.
Proof. destruct h. apply pe_refl. Qed.

Lemma pe_comp {Γ Δ Θ A} (p : @Deriv V Γ A)
    (s : Assignment Γ Δ) (t : Assignment Δ Θ) (r : Assignment Γ Θ)
    (h : ∀ B x, ProofEq@{b e} (substitute t (s B x)) (r B x))
  : ProofEq@{b e} (substitute t (substitute s p))
      (substitute r p).
Proof.
  refine (pe_trans
    (q := substitute (λ B x, substitute t (s B x)) p) _ _).
  - apply pe_tree, substitute_comp. reflexivity.
  - apply pe_sub; [apply pe_refl|exact h].
Qed.

Lemma pe_identity {Γ A} (p : @Deriv V Γ A) (s : Assignment Γ Γ)
    (h : ∀ B x, ProofEq@{b e} (s B x) (hyp x))
  : ProofEq@{b e} (substitute s p) p.
Proof.
  refine (pe_trans (pe_sub (pe_refl p) h) _).
  apply pe_tree, substitute_id. reflexivity.
Qed.

End Structural.
