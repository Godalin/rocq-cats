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
  DTT.SigmaComparison.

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
Context {R_high Q_high : Ty T Γ}
  (HR_high : is_sigma_type T A R_high B)
  (HQ_high : is_sigma_type T A Q_high B).
Definition compare_high := sigma_compare_resp T HS HR_high.
Definition split_high := sigma_compare_split T HS HR_high.
Definition identity_high := sigma_compare_id T HS.
Definition composition_high := sigma_compare_comp T HS HR_high HQ_high.
Definition inverse_high := sigma_compare_inv T HS HR_high.
Definition pairing_high := sigma_compare_pair T HS HR_high.
Definition first_high := sigma_compare_fst T HS HR_high.
Definition iso_high : LiftS@{_ _ v q} (Tm T Γ S) ≅[SetCat] LiftS@{_ _ v q} (Tm T Γ R_high) := sigma_compare_iso T HS HR_high.
Example rewrite_high (t u : Tm T Γ S) (Heq : t ≈S u)
  : sigma_compare_resp T HS HR_high t ≈S sigma_compare_resp T HS HR_high u.
Proof. rewrite Heq. reflexivity. Qed.
Context {R_low Q_low : Ty U Ξ}
  (HR_low : is_sigma_type U X R_low Y)
  (HQ_low : is_sigma_type U X Q_low Y).
Definition compare_low := sigma_compare_resp U KS HR_low.
Definition split_low := sigma_compare_split U KS HR_low.
Definition identity_low := sigma_compare_id U KS.
Definition composition_low := sigma_compare_comp U KS HR_low HQ_low.
Definition inverse_low := sigma_compare_inv U KS HR_low.
Definition pairing_low := sigma_compare_pair U KS HR_low.
Definition first_low := sigma_compare_fst U KS HR_low.
Definition iso_low : LiftS@{_ _ q v} (Tm U Ξ Z) ≅[SetCat] LiftS@{_ _ q v} (Tm U Ξ R_low) := sigma_compare_iso U KS HR_low.
Example rewrite_low (t u : Tm U Ξ Z) (Heq : t ≈S u)
  : sigma_compare_resp U KS HR_low t ≈S sigma_compare_resp U KS HR_low u.
Proof. rewrite Heq. reflexivity. Qed.
End Levels.
