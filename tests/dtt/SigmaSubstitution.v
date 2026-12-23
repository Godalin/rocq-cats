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
  DTT.Context.Section
  DTT.Context.Pullback
  DTT.Sigma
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
Context {Γ : C} {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B).
Context {Ξ : D} {X Z : Ty U Ξ} {Y : Ty U (Ξ ▹[U] X)}
  (KS : is_sigma_type U X Z Y).
Context {Δ_high : C} (σ_high : Hom Δ_high Γ).
Definition sigma_reindex_iso_high := sigma_reindex_iso T σ_high HS.
Definition sigma_reindex_square_high := sigma_reindex_square T σ_high HS.
Definition sigma_type_sub_high := sigma_type_sub T σ_high HS.
Definition sigma_reindex_inverse_square_high := sigma_reindex_inverse_square T σ_high HS.
Definition sigma_type_sub_pair_high {Θ : C} := sigma_type_sub_pair T σ_high HS (Θ := Θ).
Context {Δ_low : D} (σ_low : Hom Δ_low Ξ).
Definition sigma_reindex_iso_low := sigma_reindex_iso U σ_low KS.
Definition sigma_reindex_square_low := sigma_reindex_square U σ_low KS.
Definition sigma_type_sub_low := sigma_type_sub U σ_low KS.
Definition sigma_reindex_inverse_square_low := sigma_reindex_inverse_square U σ_low KS.
Definition sigma_type_sub_pair_low {Θ : D} := sigma_type_sub_pair U σ_low KS (Θ := Θ).
End Levels.
