From Cats Require Export
  CHL.Simple.Presheaf
  STLC.Relative.Agreement
  STLC.Normal.Substitution.
From Cats Require Import
  CHL.Simple.Semantics
  STLC.Semantics
  STLC.NbE.Normalization
  STLC.TermPresheaf.Core
  STLC.Category
  Cat.Core
  Cat.CCC.Core
  Cat.Presheaf.Exponential
  Cat.Natural
  Cat.Functor.Core
  Cat.Presheaf.Core
  Cat.Isomorphism.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.

(** * Normal Forms of IPC Proofs

    Compare normalization by decoding with normalization
    through the singleton representation. *)

(** * IPC 证明的正规形

    比较解码后正规化与经由单变量表示的正规化。 *)

Section NormalForms.
Universes b e l.
Context {B : Type@{b}} (A : Ty B).
Let C := CtxCat@{b e l} B.

Definition proof_normal_iso
  : ProofPsh A ≅[Psh C] NfSubstitutionPsh A
  := iso_trans (proof_term_psh_iso A) (term_normal_iso A).

(** The singleton representation packs all premises into a product.
    Reading its normal form recovers exactly the tree
    computed by decoding the original open proof. *)

(** 单变量表示先把假设打包成一个积。
    从该箭头读出的正规形恰好是直接解码开放证明所得的树。 *)

Lemma open_arrow_normal {Γ : Ctx B}
    (p : Deriv (to_premises Γ) (to_formula A))
  : (arrow_normal_iso A).1 Γ (open_arrow A p)
    = proof_normal_iso.1 Γ p.
Proof.
  exact (nf_tm_eq (open_arrow_coherence A p A 𝟘)).
Qed.

End NormalForms.

(** ** Proof Equality by Normalization

    Decidable atom equality suffices to compare the two trees. *)

(** ** 通过正规化判定证明相等

    原子相等可判定即可比较两棵树。 *)

Section Decisions.
Universes b e.
Context {B : Type@{b}} {Γ : list (Formula B)} {A : Formula B}.

Definition proof_eq_nf (p q : Deriv Γ A)
  : ProofEq@{b e} p q ↔ nf (to_term p) = nf (to_term q).
Proof.
  split.
  - intro h. exact (nf_tm_eq (to_term_eq h)).
  - intro h. exact (to_term_reflect (nf_eq_tm_eq _ _ h)).
Defined.

Context (d : ∀ x y : B, Decision (x = y)).

Definition proof_eq_decision (p q : Deriv Γ A)
  : Decision (ProofEq@{b e} p q)
  := decision_iff (proof_eq_nf p q)
    (nf_eq_decision d (nf (to_term p)) (nf (to_term q))).

End Decisions.

(** ** Reading Back IPC Proofs

    The proof, term and arrow routes choose the same
    representative even for non-singleton contexts. *)

(** ** IPC 证明的读回

    即使上下文含多个变量，证明、项与箭头也选取相同的代表。 *)

Section Comparison.
Context {B : Type}.

Lemma relative_nf_chl {Γ : Ctx B} {A : Ty B}
    (p : Deriv (to_premises Γ) (to_formula A))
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

Definition proof_readback {Γ A} (p : @Deriv B Γ A)
  : Tm (to_context Γ) (to_type A)
  := raw_quote (to_type A) (to_context Γ)
       (proof_interp I p (to_context Γ)
         (u (to_context Γ) (to_context Γ) idSub)).

Lemma proof_readback_agrees {Γ A} (p : @Deriv B Γ A)
  : proof_readback p = embed_nf (nf (to_term p)).
Proof.
  rewrite <- relative_nf_agrees.
  apply (func_proper (raw_quote _ _)).
  exact (proof_interp_to_term I p _ (u _ _ idSub)).
Qed.

Lemma proof_readback_arrow {Γ A} (p : @Deriv B Γ A)
  : proof_readback p
    = relative_nf_sub (open_arrow (to_type A)
        (reindex Deriv (premises_roundtrip Γ)
          (formula_roundtrip A) p)) (to_type A) 𝟘.
Proof.
  rewrite <- proof_roundtrip, relative_nf_chl, proof_readback_agrees.
  change (embed_nf (nf (to_term p))
    = embed_nf (nf (read_term (to_proof (to_term p))))).
  rewrite read_term_to_proof. reflexivity.
Qed.

(** Substitution can create a redex. Normalize once more
    after substituting the individual readbacks. *)

(** 代换可能产生新的红式。逐个代入读回结果后再正规化一次。 *)

Lemma proof_readback_component {Γ Δ} (s : @Assignment B Γ Δ) T x
  : relative_nf_sub (to_sub s) (to_type T) (to_var x)
    = proof_readback (s T x).
Proof.
  rewrite relative_nf_arrow, <- to_sub_var, proof_readback_agrees.
  reflexivity.
Qed.

Lemma proof_readback_subst {Γ Δ A} (p : @Deriv B Γ A)
    (s : Assignment Γ Δ)
  : proof_readback (substitute s p)
    = relative_nf (subst (proof_readback p)
        (relative_nf_sub (to_sub s))).
Proof.
  rewrite !proof_readback_agrees, <- relative_nf_agrees.
  rewrite (to_term_substitute p Δ s _ (to_sub_var s)).
  apply relative_nf_complete, subst_tm_proper.
  - apply nf_sound.
  - apply relative_nf_sub_sound.
Qed.

End DirectEvaluation.

(** Two proof trees satisfy the generated proof equations
    exactly when direct readback selects the same raw term. *)

(** 两棵证明树满足生成的证明等式，当且仅当直接读回的
    原始项相同。 *)

Definition proof_readback_iff@{b e +} {B : Type@{b}}
    {Γ A} (p q : @Deriv B Γ A)
  : ProofEq@{b e} p q ↔ proof_readback p = proof_readback q.
Proof.
  rewrite !proof_readback_agrees. split.
  - intro h. exact (f_equal embed_nf (fst (proof_eq_nf p q) h)).
  - intro h. apply (snd (proof_eq_nf p q)).
    apply (f_equal nf) in h. rewrite !nf_embed_nf in h. exact h.
Defined.
