From Cats Require Import
  CHL.Relative.Sound
  CHL.Relative.Readback
  CHL.Simple.Equivalence
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Presheaf.CartesianClosed
  Cat.Presheaf.Exponential.

#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_ren_scope.

Section Bounds.
Universes b e.
Constraint Set < b, b < e.
Context {B : Type@{b}} {Γ Δ : Ctx B} {A : Ty B}.

Example relative_evidence (t : Tm Γ A)
  : TmEq@{b e _} t (relative_nf t)
  := relative_nf_sound t.

Example relative_trees {s t : Tm Γ A} (p : TmEq@{b e _} s t)
  : relative_nf s = relative_nf t
  := relative_nf_complete p.

Example direct_trees (p q : SimpleProof Γ A)
  : ProofEq@{b e} p q ↔ proof_readback p = proof_readback q
  := proof_readback_iff p q.

Example relative_sub_trees (σ τ : Sub Γ Δ)
    (h : SubTmEq@{b e _} σ τ)
  : SubEq (relative_nf_sub σ) (relative_nf_sub τ)
  := relative_nf_sub_complete h.

Example free_quotient (σ : Sub Γ Δ)
  : SubTmEq@{b b _} (free_readback σ) (relative_nf_sub σ)
  := free_relative_agreement σ.

Example yoneda_preserves (C : CCC@{b e e e e})
  : CCCFct C (Psh_CCC@{b e e e e _ _ _ _ _} C)
  := EmbeddingCCCF C.

End Bounds.

Section Examples.
Let A := ty_base tt.
Let Γ := ∅ ▻ A.
Let a : Tm Γ A := # 𝟘.
Let f : Tm Γ (ty_arr A A) := ƛ (# 𝟘).

Example compute_beta : relative_nf (f · a) = a.
Proof. reflexivity. Qed.

Example compute_eta
  : relative_nf (Γ := Γ ▻ ty_arr A A) (A := ty_arr A A) (# 𝟘)
    = ƛ ((# (↑v 𝟘)) · (# 𝟘)).
Proof. reflexivity. Qed.

Example compute_sub
  : relative_nf_sub (idSub ▻Sub (f · a)) A 𝟘 = a.
Proof. reflexivity. Qed.

Example compute_product
  : relative_nf (π₁ (⟨f · a, ⋆⟩)) = a.
Proof. reflexivity. Qed.

(* These reductions start with derivations, with no call to decode. *)

Let x : SimpleProof (Γ ▻ A) A := proof_var (↑v 𝟘).
Let y : SimpleProof (Γ ▻ A) A := proof_var 𝟘.

Example proof_compute_left
  : proof_readback (proof_fst (proof_pair x y)) = # (↑v 𝟘).
Proof. reflexivity. Qed.

Example proof_compute_right
  : proof_readback (proof_snd (proof_pair x y)) = # 𝟘.
Proof. reflexivity. Qed.

Example proof_compute_beta
  : proof_readback (proof_app (proof_lam y) (proof_var 𝟘)) = a.
Proof. reflexivity. Qed.

Example proof_compute_eta
  : proof_readback (Γ := Γ ▻ ty_arr A A) (A := ty_arr A A)
      (proof_var 𝟘)
    = ƛ ((# (↑v 𝟘)) · (# 𝟘)).
Proof. reflexivity. Qed.

Example proof_compute_subst
  : proof_readback (proof_subst (Δ := Γ) (proof_lam x)
      (λ _ v, proof_var v)) = ƛ (# (↑v 𝟘)).
Proof. reflexivity. Qed.

Example proof_compute_weakening
  : proof_readback (proof_weaken A (proof_var (Γ := Γ) 𝟘))
    = # (↑v 𝟘).
Proof. reflexivity. Qed.

End Examples.
