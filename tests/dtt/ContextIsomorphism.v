From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Isomorphism
  DTT.Unit.

(* Retraction data and term sizes remain independent in both strict orders. *)
Section ContextIsomorphismLevels.
Universes o h p l a b c d.
Constraint Set < h.
Constraint h < p.
Constraint p < l.
Constraint l < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < o.
Context (C : Cat@{o h p l l}) (D : Cat@{o p h l l}).
Context (T : Fct (C^op) FamCat@{_ _ _ _ _ a c _ b d})
  (U : Fct (D^op) FamCat@{_ _ _ _ _ c a _ d b}).

Definition recovery_high_equality {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty T Γ)
  : Tm T Δ A[σ]Ty[T] →r Tm T Γ A
  := tm_sub_retract_resp T σ τ H A.

Definition recovery_low_equality {Γ Δ : D} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty U Γ)
  : Tm U Δ A[σ]Ty[U] →r Tm U Γ A
  := tm_sub_retract_resp U σ τ H A.

Definition recovery_high_equality_β {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty T Γ) (t : Tm T Γ A)
  : tm_sub_retract_resp T σ τ H A t[σ]Tm[T] ≈S t
  := tm_sub_retract_β T σ τ H A t.

Definition recovery_low_equality_β {Γ Δ : D} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty U Γ) (t : Tm U Γ A)
  : tm_sub_retract_resp U σ τ H A t[σ]Tm[U] ≈S t
  := tm_sub_retract_β U σ τ H A t.

Definition substitution_high_equality_inj {Γ Δ : C}
    (σ : Hom Δ Γ) (τ : Hom Γ Δ) (H : σ ∘ τ ≈ id)
    (A : Ty T Γ) (t u : Tm T Γ A)
  : t[σ]Tm[T] ≈S u[σ]Tm[T] → t ≈S u
  := tm_sub_inj T σ τ H A t u.

Definition substitution_low_equality_inj {Γ Δ : D}
    (σ : Hom Δ Γ) (τ : Hom Γ Δ) (H : σ ∘ τ ≈ id)
    (A : Ty U Γ) (t u : Tm U Γ A)
  : t[σ]Tm[U] ≈S u[σ]Tm[U] → t ≈S u
  := tm_sub_inj U σ τ H A t u.

Definition recovery_high_equality_η {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (K : τ ∘ σ ≈ id) (A : Ty T Γ)
    (u : Tm T Δ A[σ]Ty[T])
  : (tm_sub_retract_resp T σ τ H A u)[σ]Tm[T] ≈S u
  := tm_sub_retract_η T σ τ H K A u.

Definition recovery_low_equality_η {Γ Δ : D} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (K : τ ∘ σ ≈ id) (A : Ty U Γ)
    (u : Tm U Δ A[σ]Ty[U])
  : (tm_sub_retract_resp U σ τ H A u)[σ]Tm[U] ≈S u
  := tm_sub_retract_η U σ τ H K A u.

Definition substitution_high_equality_iso {Γ Δ : C}
    (σ : Hom Δ Γ) (H : is_iso σ) (A : Ty T Γ)
  : Tm T Γ A ≅[SetCat] Tm T Δ A[σ]Ty[T]
  := tm_sub_iso T σ H A.

Definition substitution_low_equality_iso {Γ Δ : D}
    (σ : Hom Δ Γ) (H : is_iso σ) (A : Ty U Γ)
  : Tm U Γ A ≅[SetCat] Tm U Δ A[σ]Ty[U]
  := tm_sub_iso U σ H A.

Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.

Definition unit_projection_high_equality_terms {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (B : Ty T Γ)
  : Tm T Γ B ≅[SetCat] Tm T (Γ ▹[T] A) B[context_proj T A]Ty[T]
  := tm_sub_iso T (context_proj T A) (unit_type_proj_iso T HU) B.

Definition unit_projection_low_equality_terms {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (B : Ty U Γ)
  : Tm U Γ B ≅[SetCat] Tm U (Γ ▹[U] A) B[context_proj U A]Ty[U]
  := tm_sub_iso U (context_proj U A) (unit_type_proj_iso U HU) B.

End ContextIsomorphismLevels.
