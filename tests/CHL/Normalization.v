From Cats Require Import
  CHL.Simple.Normalization
  STLC.Category
  Cat.Core
  Cat.Presheaf.Core.
From Cats.Set Require Import
  Category.Core
  Decision.

#[local]
Open Scope list_scope.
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

Example decide_proofs {X Y : Formula B}
    (p q : ProofArrow X Y)
  : Decision (ProofEq@{b e} p q)
  := proof_eq_decision d p q.

Example direct_trees {Γ A} (p q : @Deriv B Γ A)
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
  : match proof_eq_decision atom_eq (to_proof (subst t σ))
      newest with
    | inl _ => true
    | inr _ => false
    end = true
  := eq_refl.

End Computation.

Section Examples.
Let A := ty_base tt.
Let Γ := ∅ ▻ A.
Let a : Tm Γ A := # 𝟘.

(* Evaluation starts at IPC trees, including shadowed premises. *)

Let U := atom tt.
Let x : Deriv (U :: U :: nil) U := weaken U newest.
Let y : Deriv (U :: U :: nil) U := newest.

Example proof_compute_left
  : proof_readback (and_l (and_i x y)) = # (↑v 𝟘).
Proof. reflexivity. Qed.

Example proof_compute_right
  : proof_readback (and_r (and_i x y)) = # 𝟘.
Proof. reflexivity. Qed.

Example proof_compute_beta
  : proof_readback (imp_e (imp_i y) newest) = a.
Proof. reflexivity. Qed.

Example proof_compute_eta
  : proof_readback (newest (Γ := U :: nil) (A := implF U U))
    = ƛ ((# (↑v 𝟘)) · (# 𝟘)).
Proof. reflexivity. Qed.

Example proof_compute_subst
  : proof_readback
      (substitute (singleton (newest (Γ := nil) (A := U))) (imp_i x))
    = ƛ (# (↑v 𝟘)).
Proof. reflexivity. Qed.

Example proof_compute_weakening
  : proof_readback x = # (↑v 𝟘).
Proof. reflexivity. Qed.

End Examples.
