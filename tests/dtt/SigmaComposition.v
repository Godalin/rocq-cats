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
  DTT.SigmaComposition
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
Context {Γ_high Δ_high Θ_high : C} (σ_high : Hom Δ_high Γ_high)
  (τ_high : Hom Θ_high Δ_high) {A_high S_high : Ty T Γ_high}
  {B_high : Ty T (Γ_high ▹[T] A_high)}
  (HS_high : is_sigma_type T A_high S_high B_high).
Definition detect_high {Ξ : C} := context_double_lift_hom_ext T (σ_high ∘ τ_high) A_high B_high (Ξ := Ξ).
Definition iso_high := sigma_composition_iso T σ_high τ_high HS_high.
Definition base_high := sigma_composition_base T σ_high τ_high HS_high.
Definition independent_high := sigma_composition_candidate_independent T σ_high τ_high HS_high HS_high.
Definition upper_high := sigma_composition_upper T σ_high τ_high HS_high.
Definition square_high := sigma_composition_square T σ_high τ_high HS_high.
Definition unique_high := sigma_composition_unique T σ_high τ_high HS_high.
Definition inverse_square_high := sigma_composition_inverse_square T σ_high τ_high HS_high.
Definition pair_high := @sigma_composition_pair C T HC Γ_high Δ_high Θ_high σ_high τ_high A_high S_high B_high HS_high.
Context {Γ_low Δ_low Θ_low : D} (σ_low : Hom Δ_low Γ_low)
  (τ_low : Hom Θ_low Δ_low) {A_low S_low : Ty U Γ_low}
  {B_low : Ty U (Γ_low ▹[U] A_low)}
  (HS_low : is_sigma_type U A_low S_low B_low).
Definition detect_low {Ξ : D} := context_double_lift_hom_ext U (σ_low ∘ τ_low) A_low B_low (Ξ := Ξ).
Definition iso_low := sigma_composition_iso U σ_low τ_low HS_low.
Definition base_low := sigma_composition_base U σ_low τ_low HS_low.
Definition independent_low := sigma_composition_candidate_independent U σ_low τ_low HS_low HS_low.
Definition upper_low := sigma_composition_upper U σ_low τ_low HS_low.
Definition square_low := sigma_composition_square U σ_low τ_low HS_low.
Definition unique_low := sigma_composition_unique U σ_low τ_low HS_low.
Definition inverse_square_low := sigma_composition_inverse_square U σ_low τ_low HS_low.
Definition pair_low := @sigma_composition_pair D U KC Γ_low Δ_low Θ_low σ_low τ_low A_low S_low B_low HS_low.
End Levels.
