From Cats Require Export
  STLC.Relative.Agreement
  CHL.Simple.NormalForms.
From Cats Require Import
  CHL.Simple.Semantics
  STLC.Semantics
  STLC.NbE.Normalization
  Cat.Core
  Cat.CCC.Core
  Cat.Presheaf.Core
  Cat.Presheaf.Exponential
  Cat.Natural.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_var_scope.

(** * Reading Back Certified Proofs

    The proof, term and arrow routes choose the same
    representative even for non-singleton contexts. *)

(** * 带证书证明的读回

    即使上下文含多个变量，证明、项与箭头也选取相同的代表。 *)

Section Comparison.
Context {B : Type}.

Lemma relative_nf_chl {Γ : Ctx B} {A : Ty B}
    (p : SimpleProof Γ A)
  : relative_nf_sub (open_arrow A p) A 𝟘
    = embed_nf ((proof_normal_iso A).1 Γ p).
Proof.
  rewrite relative_nf_arrow.
  exact (f_equal embed_nf (open_arrow_normal A p)).
Qed.

End Comparison.

(** ** Reading Proofs Directly in the Presheaf Model

    Reflect the identity environment and interpret the rules
    of the proof there. No intermediate term is built. Only
    the comparison theorem needs the syntactic translation. *)

(** ** 在预层模型中直接读回证明

    反映恒等环境，在其中解释证明的各条规则，不构造中间项。
    仅在比较定理中使用语法翻译。 *)

Section DirectEvaluation.
Universe b.
Context {B : Type@{b}}.
Let W := RawCtxCat B : Cat@{b b b b b}.
Let C := Psh_CCC@{b b b b b _ _ _ _ _} W.
Let R (A : Ty B) : C := RawTmPsh A.
Let I (x : B) := R (ty_base x).
#[local]
Instance connectives : HasRawConnectives (C := C) R
  := RawConnectives B.
Let u := RelativeReflectN (C := C) R (RawTuples B).

Definition proof_readback {Γ A} (p : SimpleProof Γ A)
  : Tm Γ A
  := raw_quote A Γ (proof_interp I p Γ (u Γ Γ idSub)).

Lemma proof_readback_agrees {Γ A} (p : SimpleProof Γ A)
  : proof_readback p = embed_nf (nf (decode p)).
Proof.
  rewrite <- relative_nf_agrees.
  apply (func_proper (raw_quote A Γ)).
  exact (proof_interp_decode I p Γ (u Γ Γ idSub)).
Qed.

Lemma proof_readback_arrow {Γ A} (p : SimpleProof Γ A)
  : proof_readback p = relative_nf_sub (open_arrow A p) A 𝟘.
Proof. rewrite relative_nf_chl. apply proof_readback_agrees. Qed.

(** Substitution can create a redex. Normalize once more
    after substituting the individual readbacks. *)

(** 代换可能产生新的红式。逐个代入读回结果后再正规化一次。 *)

Lemma proof_readback_subst {Γ Δ A} (p : SimpleProof Γ A)
    (s : ProofSub Δ Γ)
  : proof_readback (proof_subst p s)
    = relative_nf (subst (proof_readback p)
        (λ T x, proof_readback (s T x))).
Proof.
  rewrite proof_readback_agrees, <- relative_nf_agrees, decode_subst.
  apply relative_nf_complete, subst_tm_proper.
  - rewrite proof_readback_agrees. apply nf_sound.
  - intros T x. rewrite proof_readback_agrees. apply nf_sound.
Qed.

End DirectEvaluation.

(** Two proof trees satisfy the generated proof equations
    exactly when direct readback selects the same raw term. *)

(** 两棵证明树满足生成的证明等式，当且仅当直接读回的
    原始项相同。 *)

Definition proof_readback_iff@{b e +} {B : Type@{b}}
    {Γ : Ctx B} {A : Ty B} (p q : SimpleProof Γ A)
  : ProofEq@{b e} p q ↔ proof_readback p = proof_readback q.
Proof.
  rewrite !proof_readback_agrees. split.
  - intro h. exact (f_equal embed_nf (fst (proof_eq_nf p q) h)).
  - intro h. apply (snd (proof_eq_nf p q)).
    apply (f_equal nf) in h. rewrite !nf_embed_nf in h. exact h.
Defined.
