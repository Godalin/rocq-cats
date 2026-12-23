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
  DTT.Sigma
  DTT.SigmaElimination.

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
Context (P_high : Ty T (Γ ▹[T] S)).
Definition elim_high := sigma_elim_resp T HS P_high.
Definition beta_high := sigma_elim_β T HS P_high.
Definition eta_high := sigma_elim_η T HS P_high.
Definition unique_high := sigma_elim_unique T HS P_high.
Definition pair_beta_high := @sigma_elim_pair_β _ T _ _ _ _ _ HS.
Context (P_low : Ty U (Ξ ▹[U] Z)).
Definition elim_low := sigma_elim_resp U KS P_low.
Definition beta_low := sigma_elim_β U KS P_low.
Definition eta_low := sigma_elim_η U KS P_low.
Definition unique_low := sigma_elim_unique U KS P_low.
Definition pair_beta_low := @sigma_elim_pair_β _ U _ _ _ _ _ KS.
End Levels.
