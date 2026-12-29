From Cats.CHL.Relative Require Export Correctness.
From Cats.CHL.Simple Require Export NormalForms.
From Cats.STLC Require Import Normalization.
From Cats.Cat Require Import Core Natural.
From Cats.Set.Category Require Import Core.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.

(** * Comparison with the Renaming Algorithm

    The raw computation has already been shown sound and
    strongly complete. Only now use the other algorithm's
    retraction on long forms to identify representatives. *)

(** * 与重命名算法比较

    原始计算已独立证明可靠且强完备。现在才利用另一算法
    在长正规形上的收缩性质，证明所选代表相同。 *)

Section Agreement.
Context {B : Type}.

Lemma relative_nf_agrees {Γ : Ctx B} {A : Ty B}
    (t : Tm Γ A)
  : relative_nf t = embed_nf (nf t).
Proof.
  destruct (relative_correct t) as [n [p h]].
  rewrite (nf_tm_eq h), nf_embed_nf. exact p.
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
