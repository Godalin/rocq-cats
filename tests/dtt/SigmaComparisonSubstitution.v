From Cats Require Import
  Cat.Core
  Cat.Section
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Extension
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaComparisonSubstitution
  DTT.SigmaSubstitution.

(* Independent Hom and equality orders, with independently ordered fibers. *)
Section Levels.
Universes o h p l a b c d v q.
Constraint Set < h.
Constraint h < p.
Constraint p < l.
Constraint l < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < v.
Constraint v < q.
Constraint q < o.
Context (C : Cat@{o h p l l}) (D : Cat@{o p h l l}).
Context (T : Fct (C^op) FamCat@{_ _ _ _ _ a c _ b d})
  (U : Fct (D^op) FamCat@{_ _ _ _ _ c a _ d b}).
Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.
Context {Γ_high Δ_high : C} (σ_high : Hom Δ_high Γ_high)
  {A_high S_high R_high : Ty T Γ_high}
  {B_high : Ty T (Γ_high ▹[T] A_high)}
  (HS_high : is_sigma_type T A_high S_high B_high)
  (HR_high : is_sigma_type T A_high R_high B_high).
Definition square_high := sigma_context_sub_square T σ_high HS_high HR_high.
Definition inverse_high := sigma_context_sub_inverse_square T σ_high HS_high HR_high.
Definition terms_high := sigma_compare_sub T σ_high HS_high HR_high.
Context {Γ_low Δ_low : D} (σ_low : Hom Δ_low Γ_low)
  {A_low S_low R_low : Ty U Γ_low}
  {B_low : Ty U (Γ_low ▹[U] A_low)}
  (HS_low : is_sigma_type U A_low S_low B_low)
  (HR_low : is_sigma_type U A_low R_low B_low).
Definition square_low := sigma_context_sub_square U σ_low HS_low HR_low.
Definition inverse_low := sigma_context_sub_inverse_square U σ_low HS_low HR_low.
Definition terms_low := sigma_compare_sub U σ_low HS_low HR_low.
End Levels.
