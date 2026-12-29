From Cats.CHL.Simple Require Import NormalForms.
From Cats.STLC Require Import
  Category
  RenamingCategory
  Normalization
  TypeCategory.
From Cats.Cat Require Import
  Core
  Natural
  Presheaf.Core
  Isomorphism
  Functor.Core.
From Cats.Set.Category Require Import Core Hom.

#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.

Section Bounds.
Universes b e l.
Constraint Set < b, b < e, e < l.
Context (B : Type@{b}) (d : ∀ x y : B, Decision (x = y)).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.

Example normalize_arrows (A : Ty B)
  : @ℎ2F C (∅ ▻ A) ≅[Psh C] NfSubstitutionPsh A
  := arrow_normal_iso A.

Example restrict_normal_action (A : Ty B)
  : ((NfSubstitutionPsh A : Fct (C^op) SetCat@{b e _ l}) ∘F
       (RenamingToContextF B)^opF)
    ≅N NfPsh A
  := nf_restriction_iso A.

Example normalize_proofs (A : Ty B)
  : ProofPsh A ≅[Psh C] NfSubstitutionPsh A
  := proof_normal_iso A.

Example decide_context_maps {X Y : C} (f g : Hom X Y)
  : Decision (f ≈ g)
  := sub_tm_eq_decision d f g.

Example decide_type_maps {X Y : T} (f g : Hom X Y)
  : Decision (f ≈ g)
  := sub_tm_eq_decision d f g.

Example decide_proofs {X Y : Ty B}
    (p q : SimpleProof (∅ ▻ X) Y)
  : Decision (ProofEq@{b e} p q)
  := proof_eq_decision d p q.

End Bounds.

Section Computation.
Let A := ty_base true.
Let Γ := ∅ ▻ A.
Let Δ := Γ ▻ ty_arr A A.
Let t : Tm Δ A := (# 𝟘) · (# (↑v 𝟘)).
Let σ : Sub Γ Δ := sub_id ▻Sub (ƛ (# 𝟘)).

Example creates_redex
  : subst t σ = (ƛ (# 𝟘)) · (# 𝟘)
  := eq_refl.

Example eliminates_redex
  : nf_action σ (nf t) = nf (# 𝟘 : Tm Γ A)
  := eq_refl.

Let atom_eq (x y : bool)
  : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Let X := Γ ▻ A.
Let f : Sub X X := sub_id.
Let g : Sub X X := sub_empty ▻Sub (# 𝟘) ▻Sub (# 𝟘).

Example different_older_component
  : match sub_tm_eq_decision atom_eq f g with
    | inl _ => false
    | inr _ => true
    end = true
  := eq_refl.

Example equivalent_proofs
  : match proof_eq_decision atom_eq (encode (subst t σ))
      (proof_var 𝟘) with
    | inl _ => true
    | inr _ => false
    end = true
  := eq_refl.

End Computation.
