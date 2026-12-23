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
  DTT.SigmaComparison
  DTT.SigmaEliminationComparison.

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
Context {R_high Q_high : Ty T Γ} (HR_high : is_sigma_type T A R_high B) (HQ_high : is_sigma_type T A Q_high B).
Definition context_high := sigma_context_iso T HS HR_high.
Definition base_high := sigma_context_base T HS HR_high.
Definition coordinates_high := sigma_context_coordinates T HS HR_high.
Definition inverse_high := sigma_context_inverse T HS HR_high.
Definition term_high := sigma_context_term T HS HR_high.
Definition boundary_high := sigma_elim_compare_boundary T HS HR_high.
Definition branch_high := sigma_elim_compare_branch_resp T HS HR_high.
Definition boundary_independence_high := sigma_elim_compare_branch_boundary T HS HR_high.
Definition elimination_high := sigma_elim_compare T HS HR_high.
Definition identity_high := sigma_context_id T HS.
Definition composition_high := sigma_context_comp T HS HR_high HQ_high.
Definition pairing_high {Θ : C} := sigma_context_pair T HS HR_high (Θ := Θ).
Context {R_low Q_low : Ty U Ξ} (HR_low : is_sigma_type U X R_low Y) (HQ_low : is_sigma_type U X Q_low Y).
Definition context_low := sigma_context_iso U KS HR_low.
Definition base_low := sigma_context_base U KS HR_low.
Definition coordinates_low := sigma_context_coordinates U KS HR_low.
Definition inverse_low := sigma_context_inverse U KS HR_low.
Definition term_low := sigma_context_term U KS HR_low.
Definition boundary_low := sigma_elim_compare_boundary U KS HR_low.
Definition branch_low := sigma_elim_compare_branch_resp U KS HR_low.
Definition boundary_independence_low := sigma_elim_compare_branch_boundary U KS HR_low.
Definition elimination_low := sigma_elim_compare U KS HR_low.
Definition identity_low := sigma_context_id U KS.
Definition composition_low := sigma_context_comp U KS HR_low HQ_low.
Definition pairing_low {Θ : D} := sigma_context_pair U KS HR_low (Θ := Θ).
Example retained_high (P : Ty T (Γ ▹[T] S))
    (e : P[(sigma_context_iso T HR_high HS).1]Ty[T][HR_high.1.2.1]Ty[T]
      ≈S P[HS.1.2.1]Ty[T])
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
  : sigma_elim_compare_branch_resp T HS HR_high P e b = symmetry e ▸[T] b.
Proof. reflexivity. Qed.
Example retained_low (P : Ty U (Ξ ▹[U] Z))
    (e : P[(sigma_context_iso U HR_low KS).1]Ty[U][HR_low.1.2.1]Ty[U]
      ≈S P[KS.1.2.1]Ty[U])
    (b : Tm U (Ξ ▹[U] X ▹[U] Y) P[KS.1.2.1]Ty[U])
  : sigma_elim_compare_branch_resp U KS HR_low P e b = symmetry e ▸[U] b.
Proof. reflexivity. Qed.
End Levels.
