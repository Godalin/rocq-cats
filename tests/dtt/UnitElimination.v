From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Unit
  DTT.UnitElimination.

(* Native Hom and type/term equality sizes remain independent. *)
Section EliminationLevels.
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

Definition substitution_square_high {Γ Δ Ξ Θ : C}
    (σ : Hom Δ Γ) (τ : Hom Θ Δ) (σ' : Hom Ξ Γ) (τ' : Hom Θ Ξ)
    (H : σ ∘ τ ≈ σ' ∘ τ') (A : Ty T Γ)
    (e : A[σ]Ty[T][τ]Ty[T] ≈S A[σ']Ty[T][τ']Ty[T]) (x : Tm T Γ A)
  : e ▸[T] x[σ]Tm[T][τ]Tm[T] ≈S x[σ']Tm[T][τ']Tm[T]
  := tm_sub_square T σ τ σ' τ' H A e x.

Definition substitution_square_low {Γ Δ Ξ Θ : D}
    (σ : Hom Δ Γ) (τ : Hom Θ Δ) (σ' : Hom Ξ Γ) (τ' : Hom Θ Ξ)
    (H : σ ∘ τ ≈ σ' ∘ τ') (A : Ty U Γ)
    (e : A[σ]Ty[U][τ]Ty[U] ≈S A[σ']Ty[U][τ']Ty[U]) (x : Tm U Γ A)
  : e ▸[U] x[σ]Tm[U][τ]Tm[U] ≈S x[σ']Tm[U][τ']Tm[U]
  := tm_sub_square U σ τ σ' τ' H A e x.

Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.

Definition elimination_high {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (B : Ty T (Γ ▹[T] A))
  : Tm T Γ B[(unit_type_proj_iso T HU).1]Ty[T] →r Tm T (Γ ▹[T] A) B
  := unit_elim_resp T HU B.

Definition elimination_β_high {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (B : Ty T (Γ ▹[T] A))
    (x : Tm T Γ B[(unit_type_proj_iso T HU).1]Ty[T])
  : (unit_elim_resp T HU B x)[(unit_type_proj_iso T HU).1]Tm[T] ≈S x
  := unit_elim_β T HU B x.

Definition elimination_η_high {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (B : Ty T (Γ ▹[T] A)) (x : Tm T (Γ ▹[T] A) B)
  : unit_elim_resp T HU B x[(unit_type_proj_iso T HU).1]Tm[T] ≈S x
  := unit_elim_η T HU B x.

Definition elimination_iso_high {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (B : Ty T (Γ ▹[T] A))
  : Tm T Γ B[(unit_type_proj_iso T HU).1]Ty[T] ≅[SetCat] Tm T (Γ ▹[T] A) B
  := unit_elim_iso T HU B.

Definition elimination_unique_high {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (B : Ty T (Γ ▹[T] A))
    (x : Tm T Γ B[(unit_type_proj_iso T HU).1]Ty[T])
    (y : Tm T (Γ ▹[T] A) B)
    (H : y[(unit_type_proj_iso T HU).1]Tm[T] ≈S x)
  : y ≈S unit_elim_resp T HU B x
  := unit_elim_unique T HU B x y H.

Definition elimination_motive_square_high {Γ Δ : C}
    {A : Ty T Γ} {E : Ty T Δ} (HU : is_unit_type T A) (HK : is_unit_type T E)
    (σ : Hom Δ Γ) (k : Hom (Δ ▹[T] E) (Γ ▹[T] A))
    (H : context_proj T A ∘ k ≈ σ ∘ context_proj T E)
    (B : Ty T (Γ ▹[T] A))
  : B[k]Ty[T][(unit_type_proj_iso T HK).1]Ty[T]
      ≈S B[(unit_type_proj_iso T HU).1]Ty[T][σ]Ty[T]
  := unit_elim_motive_square T HU HK σ k H B.

Definition elimination_square_high {Γ Δ : C}
    {A : Ty T Γ} {E : Ty T Δ} (HU : is_unit_type T A) (HK : is_unit_type T E)
    (σ : Hom Δ Γ) (k : Hom (Δ ▹[T] E) (Γ ▹[T] A))
    (H : context_proj T A ∘ k ≈ σ ∘ context_proj T E)
    (B : Ty T (Γ ▹[T] A))
    (e : B[k]Ty[T][(unit_type_proj_iso T HK).1]Ty[T]
      ≈S B[(unit_type_proj_iso T HU).1]Ty[T][σ]Ty[T])
    (x : Tm T Γ B[(unit_type_proj_iso T HU).1]Ty[T])
  : (unit_elim_resp T HU B x)[k]Tm[T] ≈S
      unit_elim_resp T HK B[k]Ty[T] (symmetry e ▸[T] x[σ]Tm[T])
  := unit_elim_square T HU HK σ k H B e x.

Definition elimination_low {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (B : Ty U (Γ ▹[U] A))
  : Tm U Γ B[(unit_type_proj_iso U HU).1]Ty[U] →r Tm U (Γ ▹[U] A) B
  := unit_elim_resp U HU B.

Definition elimination_β_low {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (B : Ty U (Γ ▹[U] A))
    (x : Tm U Γ B[(unit_type_proj_iso U HU).1]Ty[U])
  : (unit_elim_resp U HU B x)[(unit_type_proj_iso U HU).1]Tm[U] ≈S x
  := unit_elim_β U HU B x.

Definition elimination_η_low {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (B : Ty U (Γ ▹[U] A)) (x : Tm U (Γ ▹[U] A) B)
  : unit_elim_resp U HU B x[(unit_type_proj_iso U HU).1]Tm[U] ≈S x
  := unit_elim_η U HU B x.

Definition elimination_iso_low {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (B : Ty U (Γ ▹[U] A))
  : Tm U Γ B[(unit_type_proj_iso U HU).1]Ty[U] ≅[SetCat] Tm U (Γ ▹[U] A) B
  := unit_elim_iso U HU B.

Definition elimination_unique_low {Γ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (B : Ty U (Γ ▹[U] A))
    (x : Tm U Γ B[(unit_type_proj_iso U HU).1]Ty[U])
    (y : Tm U (Γ ▹[U] A) B)
    (H : y[(unit_type_proj_iso U HU).1]Tm[U] ≈S x)
  : y ≈S unit_elim_resp U HU B x
  := unit_elim_unique U HU B x y H.

Definition elimination_motive_square_low {Γ Δ : D}
    {A : Ty U Γ} {E : Ty U Δ} (HU : is_unit_type U A) (HK : is_unit_type U E)
    (σ : Hom Δ Γ) (k : Hom (Δ ▹[U] E) (Γ ▹[U] A))
    (H : context_proj U A ∘ k ≈ σ ∘ context_proj U E)
    (B : Ty U (Γ ▹[U] A))
  : B[k]Ty[U][(unit_type_proj_iso U HK).1]Ty[U]
      ≈S B[(unit_type_proj_iso U HU).1]Ty[U][σ]Ty[U]
  := unit_elim_motive_square U HU HK σ k H B.

Definition elimination_square_low {Γ Δ : D}
    {A : Ty U Γ} {E : Ty U Δ} (HU : is_unit_type U A) (HK : is_unit_type U E)
    (σ : Hom Δ Γ) (k : Hom (Δ ▹[U] E) (Γ ▹[U] A))
    (H : context_proj U A ∘ k ≈ σ ∘ context_proj U E)
    (B : Ty U (Γ ▹[U] A))
    (e : B[k]Ty[U][(unit_type_proj_iso U HK).1]Ty[U]
      ≈S B[(unit_type_proj_iso U HU).1]Ty[U][σ]Ty[U])
    (x : Tm U Γ B[(unit_type_proj_iso U HU).1]Ty[U])
  : (unit_elim_resp U HU B x)[k]Tm[U] ≈S
      unit_elim_resp U HK B[k]Ty[U] (symmetry e ▸[U] x[σ]Tm[U])
  := unit_elim_square U HU HK σ k H B e x.

(* Canonical substitution supplies a square without extra pullback data. *)
Definition ordinary_substitution_high {Γ Δ : C} {A : Ty T Γ}
    (HU : is_unit_type T A) (σ : Hom Δ Γ) (B : Ty T (Γ ▹[T] A))
    (x : Tm T Γ B[(unit_type_proj_iso T HU).1]Ty[T])
  := unit_elim_square T HU (unit_type_sub T σ HU) σ σ^+[T, A]
      (context_lift_proj T σ A) B
      (unit_elim_motive_square T HU (unit_type_sub T σ HU) σ σ^+[T, A]
        (context_lift_proj T σ A) B) x.

(* Canonical substitution supplies a square without extra pullback data. *)
Definition ordinary_substitution_low {Γ Δ : D} {A : Ty U Γ}
    (HU : is_unit_type U A) (σ : Hom Δ Γ) (B : Ty U (Γ ▹[U] A))
    (x : Tm U Γ B[(unit_type_proj_iso U HU).1]Ty[U])
  := unit_elim_square U HU (unit_type_sub U σ HU) σ σ^+[U, A]
      (context_lift_proj U σ A) B
      (unit_elim_motive_square U HU (unit_type_sub U σ HU) σ σ^+[U, A]
        (context_lift_proj U σ A) B) x.

End EliminationLevels.
