From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Unit.

(* Candidate transport needs no chosen context extension or terminal object. *)
Section CandidateLevels.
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

Definition unit_high_equality_conversion {Γ : C} {A B : Ty T Γ}
    (e : A ≈S B) (HU : is_unit_type T A)
  : is_unit_type T B
  := unit_type_conv T e HU.

Definition unit_low_equality_conversion {Γ : D} {A B : Ty U Γ}
    (e : A ≈S B) (HU : is_unit_type U A)
  : is_unit_type U B
  := unit_type_conv U e HU.

Definition unit_high_equality_substitution {Γ Δ : C} {A : Ty T Γ}
    (σ : Hom Δ Γ) (HU : is_unit_type T A)
  : is_unit_type T A[σ]Ty[T]
  := unit_type_sub T σ HU.

Definition unit_low_equality_substitution {Γ Δ : D} {A : Ty U Γ}
    (σ : Hom Δ Γ) (HU : is_unit_type U A)
  : is_unit_type U A[σ]Ty[U]
  := unit_type_sub U σ HU.

Definition unit_high_equality_coherence {Γ Δ Θ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  : ty_sub_comp T σ τ A ▸[T] ((HU Δ σ).1)[τ]Tm[T]
      ≈S (HU Θ (σ ∘ τ)).1
  := unit_type_term_sub T HU σ τ.

Definition unit_low_equality_coherence {Γ Δ Θ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  : ty_sub_comp U σ τ A ▸[U] ((HU Δ σ).1)[τ]Tm[U]
      ≈S (HU Θ (σ ∘ τ)).1
  := unit_type_term_sub U HU σ τ.

Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.

Definition unit_high_equality_inverse {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A)
  : Hom Γ (Γ ▹[T] A)
  := (unit_type_proj_iso T HU).1.

Definition unit_low_equality_inverse {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A)
  : Hom Γ (Γ ▹[U] A)
  := (unit_type_proj_iso U HU).1.

Definition unit_high_equality_recovery {Γ : C} (A : Ty T Γ)
    (H : is_iso (context_proj T A))
  : is_unit_type T A
  := unit_type_of_proj_iso T A H.

Definition unit_low_equality_recovery {Γ : D} (A : Ty U Γ)
    (H : is_iso (context_proj U A))
  : is_unit_type U A
  := unit_type_of_proj_iso U A H.

Definition unit_high_equality_criterion {Γ : C} (A : Ty T Γ)
  : is_unit_type T A ↔ is_iso (context_proj T A)
  := unit_type_iff_proj_iso T A.

Definition unit_low_equality_criterion {Γ : D} (A : Ty U Γ)
  : is_unit_type U A ↔ is_iso (context_proj U A)
  := unit_type_iff_proj_iso U A.

End CandidateLevels.
