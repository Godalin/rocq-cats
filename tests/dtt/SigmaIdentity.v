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
  DTT.SigmaIdentity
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
Context {Γ_high : C} {A_high S_high : Ty T Γ_high}
  {B_high : Ty T (Γ_high ▹[T] A_high)}
  (HS_high : is_sigma_type T A_high S_high B_high).
Definition boundary_high := @sigma_identity_boundary _ T _ Γ_high A_high B_high.
Definition candidate_high := sigma_identity_candidate T HS_high.
Definition forward_high := sigma_identity_forward T HS_high.
Definition inverse_high := sigma_identity_inverse T HS_high.
Definition pair_high {Θ : C} := sigma_identity_pair T HS_high (Θ := Θ).
Definition term_high := sigma_identity_term T HS_high.
Context {Γ_low : D} {A_low S_low : Ty U Γ_low}
  {B_low : Ty U (Γ_low ▹[U] A_low)}
  (HS_low : is_sigma_type U A_low S_low B_low).
Definition boundary_low := @sigma_identity_boundary _ U _ Γ_low A_low B_low.
Definition candidate_low := sigma_identity_candidate U HS_low.
Definition forward_low := sigma_identity_forward U HS_low.
Definition inverse_low := sigma_identity_inverse U HS_low.
Definition pair_low {Θ : D} := sigma_identity_pair U HS_low (Θ := Θ).
Definition term_low := sigma_identity_term U HS_low.
End Levels.
