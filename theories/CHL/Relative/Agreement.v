From Cats.CHL.Relative Require Export Correctness.
From Cats.CHL.Simple Require Export NormalForms.
From Cats.STLC Require Import Normalization LogicalRelation.
From Cats.Cat Require Import Core Natural.
From Cats.Set.Category Require Import Core.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ren_scope.

(** * Comparison with the Renaming Algorithm

    The raw computation has already been shown sound and
    strongly complete. Only now use the other algorithm's
    retraction on long forms to identify representatives. *)

(** * 与重命名算法比较

    原始计算已独立证明可靠且强完备。现在才利用另一算法
    在长正规形上的收缩性质，证明所选代表相同。 *)

Section Agreement.
Context {B : Type}.

(** Two semantic values in different presheaf models
    yield the same tree if both realize the same term. *)

(** 两种预层模型中的语义值若实现同一项，
    就读回为同一棵树。 *)

Lemma quote_reify {A : Ty B} {Γ : Ctx B}
    (t : Tm Γ A) v w (h : Glued A Γ t v)
    (k : Realizes A Γ t w)
  : raw_quote A Γ v
    = embed_nf (reify_sem (TypeReification A) Γ w).
Proof.
  destruct (fst (glued_comparison A) Γ t v h) as [n [p r]].
  pose proof (nf_tm_eq (tm_eq_trans (tm_eq_sym r)
    (realizes_reify A Γ t w k))) as e.
  rewrite !nf_embed_nf in e. rewrite p, e. reflexivity.
Qed.

(** The environments may live on different worlds. They
    need only realize the same syntactic substitution. *)

(** 两份环境可属于不同的世界模型，只需实现同一语法代换。 *)

Lemma quote_eval {A : Ty B} {Γ Δ : Ctx B}
    (t : Tm Γ A) (σ : Sub Δ Γ) {Z} ρ z γ
    (h : GluedEnv (Z := Z) σ ρ z) (k : EnvRealizes Γ Δ σ γ)
  : raw_quote A Δ
      (tm_eval _ t ρ Δ z)
    = embed_nf (reify_sem (TypeReification A) Δ (eval t Δ γ)).
Proof.
  exact (quote_reify t[σ] _ _
    (glued_eval t Δ σ Z ρ z h) (eval_realizes t Δ σ γ k)).
Qed.

Lemma quote_reflect_ne {A : Ty B} {Γ : Ctx B} (n : Ne Γ A)
  : raw_quote A Γ (raw_reflect A Γ (embed_ne n))
    = embed_nf (eta_expand_ne n).
Proof.
  rewrite <- reify_reflect_eta.
  exact (quote_reify (embed_ne n) _ _
    (snd (glued_comparison A) Γ n)
    (realizes_reflect A Γ _ n (tm_eq_refl _))).
Qed.

Lemma relative_nf_agrees {Γ : Ctx B} {A : Ty B}
    (t : Tm Γ A)
  : relative_nf t = embed_nf (nf t).
Proof.
  apply (quote_reify t _ _ (glued_term t)).
  apply eval_reflected_realizes.
  intros U x. exact (reflected_env_lookup Γ Γ idRen U x).
Qed.

Lemma relative_nf_idempotent {Γ : Ctx B} {A : Ty B}
    (t : Tm Γ A)
  : relative_nf (relative_nf t) = relative_nf t.
Proof. symmetry. apply relative_nf_complete, relative_nf_sound. Qed.

Lemma relative_nf_rename {Γ : Ctx B} {A : Ty B}
    {Δ : Ctx B} (ρ : Ren Δ Γ) (t : Tm Γ A)
  : relative_nf (rename t ρ) = rename (relative_nf t) ρ.
Proof.
  rewrite !relative_nf_agrees.
  exact (eq_trans (f_equal embed_nf (nf_rename t Δ ρ))
    (embed_rename_nf (nf t) ρ)).
Qed.

Lemma relative_nf_subst {Γ : Ctx B} {A : Ty B}
    {Δ : Ctx B} (σ : Sub Δ Γ) (t : Tm Γ A)
  : relative_nf (subst t σ) = embed_nf (nf_action σ (nf t)).
Proof.
  rewrite relative_nf_agrees, nf_action_normalize. reflexivity.
Qed.

Lemma relative_nf_arrow {Γ : Ctx B} {Δ : Ctx B} (σ : Sub Γ Δ) U x
  : relative_nf_sub σ U x = embed_nf (nf (σ U x)).
Proof. rewrite relative_nf_component. apply relative_nf_agrees. Qed.

(** The proof, term and arrow routes all choose the same
    representative, even when packing a non-singleton context. *)

(** 证明、项和箭头三条路线选取同一代表，即使打包的是多变量上下文。 *)

Lemma relative_nf_chl {Γ : Ctx B} {A : Ty B}
    (p : SimpleProof Γ A)
  : relative_nf_sub (open_arrow A p) A 𝟘
    = embed_nf ((proof_normal_iso A).1 Γ p).
Proof.
  rewrite relative_nf_arrow.
  exact (f_equal embed_nf (open_arrow_normal A p)).
Qed.

End Agreement.
