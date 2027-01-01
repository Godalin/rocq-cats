From Cats Require Export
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
