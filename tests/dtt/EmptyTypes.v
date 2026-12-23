From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Initial
  DTT.Empty.

(* Both native Hom orders and both fiber equality orders remain available. *)
Section Levels.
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
Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.

Definition initial_high {Γ : C} (H : is_initial Γ) (A : Ty T Γ)
  := initial_context_term T H A.
Definition initial_low {Γ : D} (H : is_initial Γ) (A : Ty U Γ)
  := initial_context_term U H A.
Definition initial_unique_high {Γ : C} (H : is_initial Γ)
    (A : Ty T Γ) (t : Tm T Γ A)
  := initial_context_term_unique T H A t.
Definition initial_unique_low {Γ : D} (H : is_initial Γ)
    (A : Ty U Γ) (t : Tm U Γ A)
  := initial_context_term_unique U H A t.
Definition initial_conversion_high {Γ : C} (H : is_initial Γ)
    (A B : Ty T Γ) (e : A ≈S B)
  := initial_context_term_conv T H e.
Definition initial_conversion_low {Γ : D} (H : is_initial Γ)
    (A B : Ty U Γ) (e : A ≈S B)
  := initial_context_term_conv U H e.
Definition initial_sub_high {Γ Δ : C} (H : is_initial Γ) (K : is_initial Δ)
    (σ : Hom Δ Γ) (A : Ty T Γ)
  := initial_context_term_sub T H K σ A.
Definition initial_sub_low {Γ Δ : D} (H : is_initial Γ) (K : is_initial Δ)
    (σ : Hom Δ Γ) (A : Ty U Γ)
  := initial_context_term_sub U H K σ A.
Definition empty_high {Γ : C} {A : Ty T Γ} (H : is_empty_type T A)
    (B : Ty T (Γ ▹[T] A)) := empty_elim T H B.
Definition empty_low {Γ : D} {A : Ty U Γ} (H : is_empty_type U A)
    (B : Ty U (Γ ▹[U] A)) := empty_elim U H B.
Definition empty_sub_high {Γ Δ : C} {A : Ty T Γ} {B : Ty T Δ}
    (H : is_empty_type T A) (K : is_empty_type T B)
    (k : Hom (Δ ▹[T] B) (Γ ▹[T] A)) (E : Ty T (Γ ▹[T] A))
  := empty_elim_sub T H K k E.
Definition empty_sub_low {Γ Δ : D} {A : Ty U Γ} {B : Ty U Δ}
    (H : is_empty_type U A) (K : is_empty_type U B)
    (k : Hom (Δ ▹[U] B) (Γ ▹[U] A)) (E : Ty U (Γ ▹[U] A))
  := empty_elim_sub U H K k E.
End Levels.
