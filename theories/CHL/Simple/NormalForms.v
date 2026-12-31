From Cats Require Export
  CHL.Simple.CurryHoward
  CHL.Simple.Presheaf
  CHL.Simple.Coherence
  STLC.Normal.Substitution.
From Cats Require Import
  STLC.TermPresheaf.Core
  STLC.Category
  Cat.Core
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
Open Scope stlc_ren_scope.

(** * Normal Forms of Certified Proofs

    Compare normalization by decoding with normalization
    through the singleton representation. *)

(** * 带证书证明的正规形

    比较解码后正规化与经由单变量表示的正规化。 *)

Section NormalForms.
Universes b e l.
Context {B : Type@{b}} (A : Ty B).
Let C := CtxCat@{b e l} B.

Definition proof_normal_iso
  : ProofPsh A ≅[Psh C] NfSubstitutionPsh A
  := iso_trans (proof_term_psh_iso A) (term_normal_iso A).

(** The CCC route packs the hypotheses into one product.
    Reading its normal form recovers exactly the tree
    computed by decoding the original open proof. *)

(** 笛卡尔闭函子路线先把假设打包成一个积。
    从该箭头读出的正规形恰好是直接解码开放证明所得的树。 *)

Lemma open_arrow_normal {Γ : Ctx B} (p : SimpleProof Γ A)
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
Context {B : Type@{b}} {Γ : Ctx B} {A : Ty B}.

Definition proof_eq_nf (p q : SimpleProof Γ A)
  : ProofEq@{b e} p q ↔ nf (decode p) = nf (decode q)
  := (λ h, nf_tm_eq (decode_eq h),
      λ h, reflect_eq (nf_eq_tm_eq _ _ h)).

Context (d : ∀ x y : B, Decision (x = y)).

Definition proof_eq_decision (p q : SimpleProof Γ A)
  : Decision (ProofEq@{b e} p q)
  := decision_iff (proof_eq_nf p q)
    (nf_eq_decision d (nf (decode p)) (nf (decode q))).

End Decisions.
