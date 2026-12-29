From Cats.CHL.Simple Require Import Equivalence.
From Cats.STLC Require Import
  Semantics
  Equational.
From Cats.Cat Require Import
  Core
  Terminal
  Product.Core
  Exponential.Core
  CCC.Core.

#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.

(** * Interpretation of Proofs in a CCC

    Fix the interpretation of the atoms. Each certified rule
    acts directly on arrows out of a common source. Implication
    introduction extends the environment before currying. *)

(** * 证明在笛卡尔闭范畴中的解释

    固定原子公式的解释。每条经过验证的规则直接作用于同源态射。
    蕴含引入先扩充环境，再做柯里化。 *)

Section Models.
Universes b e.
Context {B : Type@{b}} {C : CCC} (I : B → C).

Definition proof_eval {Γ A} {p : @Tree B Γ A}
    (h : InFragment p)
  : ∀ X, Env I X Γ → Hom X (TyI I A).
Proof.
  induction h; intros X ρ.
  - exact (ρ _ x).
  - exact !.
  - exact ⟨IHh1 X ρ, IHh2 X ρ⟩.
  - exact (π1 ∘ IHh X ρ).
  - exact (π2 ∘ IHh X ρ).
  - exact (ƛ (IHh _ (env_lift I ρ))).
  - exact (app (IHh1 X ρ) (IHh2 X ρ)).
Defined.

Lemma proof_eval_decode {Γ A} {p : @Tree B Γ A}
    (h : InFragment p)
  : ∀ X (ρ : Env I X Γ),
      proof_eval h X ρ ≈ tm_eval I (tm_of_deriv h) ρ.
Proof.
  induction h; intros X ρ; cbn.
  - reflexivity.
  - reflexivity.
  - apply product_pair_proper; auto.
  - rewrite IHh. reflexivity.
  - rewrite IHh. reflexivity.
  - apply exp_curry_proper. apply IHh.
  - apply exp_app_proper; auto.
Qed.

Definition proof_interp {Γ A} (p : @SimpleProof B Γ A)
  : Hom (CtxI I Γ) (TyI I A)
  := proof_eval p.2 _ (ctx_env I Γ).

Lemma proof_interp_decode {Γ A} (p : @SimpleProof B Γ A)
  : proof_interp p ≈ tm_interp I (decode p).
Proof. apply proof_eval_decode. Qed.

Lemma proof_interp_sound {Γ A} {p q : @SimpleProof B Γ A}
    (h : ProofEq@{b e} p q)
  : proof_interp p ≈ proof_interp q.
Proof.
  rewrite !proof_interp_decode.
  exact (@tm_interp_sound B C I Γ A _ _ (decode_eq h)).
Qed.

End Models.

(** ** Equational Completeness

    Quantify over models at a bound containing the syntactic
    CCC. Decode both proofs and apply term completeness. The
    converse uses soundness in each individual model. *)

(** ** 等式完备性

    在容纳语法笛卡尔闭范畴的宇宙界内考虑所有模型。
    解码两个证明后应用项的完备性，反向使用各模型中的可靠性。 *)

Definition ProofModelEq@{b e l +} {B : Type@{b}} {Γ : Ctx B}
    {A : Ty B} (p q : SimpleProof Γ A)
  : Type
  := ∀ (C : CCC@{b b e l l}) (I : B → C),
      @HomEq C _ _ (@proof_interp B C I Γ A p)
        (@proof_interp B C I Γ A q).

Theorem proof_soundness_iff_completeness@{b e l +}
    {B : Type@{b}} {Γ : Ctx B} {A : Ty B}
    (p q : SimpleProof Γ A)
  : ProofEq@{b e} p q
    ↔ ProofModelEq@{b e l _ _ _ _ _} p q.
Proof.
  split.
  - intros h C I. exact (@proof_interp_sound B C I Γ A p q h).
  - intro h. apply reflect_eq.
    apply (snd (tm_soundness_iff_completeness
      (decode p) (decode q))).
    intros C I. specialize (h C I).
    rewrite !proof_interp_decode in h. exact h.
Defined.
