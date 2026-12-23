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
  DTT.SigmaAssociativity
  DTT.SigmaPresentation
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
Context {Γ_high Δ_high Θ_high Ξ_high : C} (σ_high : Hom Δ_high Γ_high)
  (τ_high : Hom Θ_high Δ_high) (υ_high : Hom Ξ_high Θ_high)
  {A_high S_high : Ty T Γ_high} {B_high : Ty T (Γ_high ▹[T] A_high)}
  (HS_high : is_sigma_type T A_high S_high B_high).
Definition boundary_high := sigma_associativity_boundary T σ_high τ_high υ_high (S := S_high).
Definition left_high := sigma_associativity_left T σ_high τ_high υ_high HS_high.
Definition right_high := sigma_associativity_right T σ_high τ_high υ_high HS_high.
Definition left_normalize_high := sigma_associativity_left_normalize T σ_high τ_high υ_high HS_high.
Definition forward_high := sigma_associativity_forward T σ_high τ_high υ_high HS_high.
Definition inverse_high := sigma_associativity_inverse T σ_high τ_high υ_high HS_high.
Definition inverse_square_high := sigma_associativity_inverse_square T σ_high τ_high υ_high HS_high.
Definition base_high := sigma_associativity_base T σ_high τ_high υ_high HS_high.
Definition pair_high {Ω : C} := sigma_associativity_pair T σ_high τ_high υ_high HS_high (Ω := Ω).
Definition presentation_iso_high := sigma_presentation_iso T HS_high HS_high (reflexivity S_high).
Definition presentation_base_high := sigma_presentation_base T HS_high HS_high (reflexivity S_high).
Definition presentation_inverse_square_high := sigma_presentation_inverse_square T HS_high HS_high (reflexivity S_high).
Definition presentation_witness_independent_high := sigma_presentation_witness_independent T HS_high HS_high (reflexivity S_high) (reflexivity S_high).
Definition presentation_comp_high := sigma_presentation_comp T HS_high HS_high HS_high (reflexivity S_high) (reflexivity S_high) (reflexivity S_high).
Definition presentation_id_high := sigma_presentation_id T HS_high (reflexivity S_high).
Context {Γ_low Δ_low Θ_low Ξ_low : D} (σ_low : Hom Δ_low Γ_low)
  (τ_low : Hom Θ_low Δ_low) (υ_low : Hom Ξ_low Θ_low)
  {A_low S_low : Ty U Γ_low} {B_low : Ty U (Γ_low ▹[U] A_low)}
  (HS_low : is_sigma_type U A_low S_low B_low).
Definition boundary_low := sigma_associativity_boundary U σ_low τ_low υ_low (S := S_low).
Definition left_low := sigma_associativity_left U σ_low τ_low υ_low HS_low.
Definition right_low := sigma_associativity_right U σ_low τ_low υ_low HS_low.
Definition left_normalize_low := sigma_associativity_left_normalize U σ_low τ_low υ_low HS_low.
Definition forward_low := sigma_associativity_forward U σ_low τ_low υ_low HS_low.
Definition inverse_low := sigma_associativity_inverse U σ_low τ_low υ_low HS_low.
Definition inverse_square_low := sigma_associativity_inverse_square U σ_low τ_low υ_low HS_low.
Definition base_low := sigma_associativity_base U σ_low τ_low υ_low HS_low.
Definition pair_low {Ω : D} := sigma_associativity_pair U σ_low τ_low υ_low HS_low (Ω := Ω).
Definition presentation_iso_low := sigma_presentation_iso U HS_low HS_low (reflexivity S_low).
Definition presentation_base_low := sigma_presentation_base U HS_low HS_low (reflexivity S_low).
Definition presentation_inverse_square_low := sigma_presentation_inverse_square U HS_low HS_low (reflexivity S_low).
Definition presentation_witness_independent_low := sigma_presentation_witness_independent U HS_low HS_low (reflexivity S_low) (reflexivity S_low).
Definition presentation_comp_low := sigma_presentation_comp U HS_low HS_low HS_low (reflexivity S_low) (reflexivity S_low) (reflexivity S_low).
Definition presentation_id_low := sigma_presentation_id U HS_low (reflexivity S_low).
End Levels.
