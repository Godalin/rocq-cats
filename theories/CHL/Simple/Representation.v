From Cats Require Import
  CHL.Simple.Translation
  CHL.Simple.Raw
  CHL.Simple.Equivalence
  CHL.Simple.Initial
  CHL.Simple.Independent
  Cat.Core
  Cat.Terminal
  Cat.CCC.Model
  Cat.Isomorphism.
From Cats Require
  Logic.IPC.CCC.Universal.
From Cats.Set.Category Require Import
  Core.

(** * Two Representations of Fragment Proofs

    The same term represents an intrinsic proof and a full IPC
    tree certified to stay in the fragment. Raw equality ignores
    the certificate. The second comparison respects and reflects
    the independently generated proof equations. *)

(** * 片段证明的两种表示

    同一个项既表示片段内的推导，也表示带有片段见证的完整 IPC
    推导树。原始相等忽略见证，第二个比较保持并反映两边独立
    生成的证明等式。 *)

Section Representations.
Universes b e.
Context {B : Type@{b}} (Γ : list (IPC.CCC.Core.Formula B))
    (A : IPC.CCC.Core.Formula B).

Definition CertifiedRawIso
  : RawProofS (to_context Γ) (to_type A)
    ≅[SetCat@{b e _ _}] Translation.RawS (IPC.CCC.Core.Deriv Γ A)
  := iso_trans (raw_curry_howard_iso _ _) (iso_symm (IPCRawIso Γ A)).

Definition CertifiedProofIso
  : Equivalence.ProofS (to_context Γ) (to_type A)
    ≅[SetCat@{b e _ _}] IPC.CCC.Category.ProofS B Γ A
  := iso_trans (proof_term_iso _ _) (iso_symm (IPCProofTermIso Γ A)).

End Representations.

(** Taking the route through certified full IPC trees gives
    the same model map, including the comparison on atoms. *)

(** 经过带片段见证的完整 IPC 推导树得到同一个模型映射，
    包括原子上的比较。 *)

Section Models.
Universes b e l.
Context (B : Type@{b}).
Let L := IPC.CCC.Universal.ProofModel B : CCCModel@{b l b b e} B.

Definition IPCCertifiedModelIso
  : L ≅[CCCModelCat B] CertifiedModel B
  := initial_unique (IPC.CCC.Universal.ProofModel_initial B)
       (CertifiedModel_initial B).

Lemma IPCContextModelIso_forward
  : (IPCContextModelIso B).1
    ≈ (CHLModelIso B).1 ∘ IPCCertifiedModelIso.1.
Proof.
  apply initial_arrow_eq. apply IPC.CCC.Universal.ProofModel_initial.
Qed.

Lemma IPCContextModelIso_inverse
  : (IPCContextModelIso B).2.1
    ≈ IPCCertifiedModelIso.2.1 ∘ (CHLModelIso B).2.1.
Proof. apply initial_arrow_eq. apply CtxModel_initial. Qed.

End Models.
