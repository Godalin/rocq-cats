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
  DTT.Context.Pullback
  DTT.Context.LiftIsomorphism.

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
Context {Γ_high Δ_high : C} (σ_high : Hom Δ_high Γ_high) (H_high : is_iso σ_high) (A_high : Ty T Γ_high).
Definition context_lift_is_iso_high := context_lift_is_iso T σ_high H_high A_high.
Definition context_lift_inv_high := context_lift_inv T σ_high H_high A_high.
Definition context_lift_inv_l_high := context_lift_inv_l T σ_high H_high A_high.
Definition context_lift_inv_r_high := context_lift_inv_r T σ_high H_high A_high.
Definition context_lift_inv_proj_high := context_lift_inv_proj T σ_high H_high A_high.
Definition context_lift_inv_unique_high := context_lift_inv_unique T σ_high H_high A_high.
Definition pair_high {Θ : C} := context_lift_inv_pair T σ_high H_high A_high (Θ := Θ).
Example stored_high : context_lift_inv T σ_high H_high A_high = (context_lift_is_iso T σ_high H_high A_high).1.
Proof. reflexivity. Qed.
Context {Γ_low Δ_low : D} (σ_low : Hom Δ_low Γ_low) (H_low : is_iso σ_low) (A_low : Ty U Γ_low).
Definition context_lift_is_iso_low := context_lift_is_iso U σ_low H_low A_low.
Definition context_lift_inv_low := context_lift_inv U σ_low H_low A_low.
Definition context_lift_inv_l_low := context_lift_inv_l U σ_low H_low A_low.
Definition context_lift_inv_r_low := context_lift_inv_r U σ_low H_low A_low.
Definition context_lift_inv_proj_low := context_lift_inv_proj U σ_low H_low A_low.
Definition context_lift_inv_unique_low := context_lift_inv_unique U σ_low H_low A_low.
Definition pair_low {Θ : D} := context_lift_inv_pair U σ_low H_low A_low (Θ := Θ).
Example stored_low : context_lift_inv U σ_low H_low A_low = (context_lift_is_iso U σ_low H_low A_low).1.
Proof. reflexivity. Qed.
End Levels.
