From Cats Require Import
  CHL.Simple.Readback
  STLC.Category
  Cat.Core
  Cat.Presheaf.Core.
From Cats.Set Require Import
  Category.Core
  Decision.

#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ren_scope.

Section Bounds.
Universes b e l.
Constraint Set < b, b < e, e < l.
Context (B : Type@{b}) (d : ∀ x y : B, Decision (x = y)).
Let C := CtxCat@{b e l} B.

Example normalize_proofs (A : Ty B)
  : ProofPsh A ≅[Psh C] NfSubstitutionPsh A
  := proof_normal_iso A.

Example decide_proofs {X Y : Ty B}
    (p q : SimpleProof (∅ ▻ X) Y)
  : Decision (ProofEq@{b e} p q)
  := proof_eq_decision d p q.

Example direct_trees {Γ : Ctx B} {A : Ty B} (p q : SimpleProof Γ A)
  : ProofEq@{b e} p q ↔ proof_readback p = proof_readback q
  := proof_readback_iff p q.

End Bounds.

Section Computation.
Let A := ty_base true.
Let Γ := ∅ ▻ A.
Let Δ := Γ ▻ ty_arr A A.
Let t : Tm Δ A := (# 𝟘) · (# (↑v 𝟘)).
Let σ : Sub Γ Δ := sub_id ▻Sub (ƛ (# 𝟘)).

Let atom_eq (x y : bool)
  : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Example equivalent_proofs
  : match proof_eq_decision atom_eq (encode (subst t σ))
      (proof_var 𝟘) with
    | inl _ => true
    | inr _ => false
    end = true
  := eq_refl.

End Computation.

Section Examples.
Let A := ty_base tt.
Let Γ := ∅ ▻ A.
Let a : Tm Γ A := # 𝟘.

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
