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
  DTT.Context.Isomorphism
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaSubstitution
  DTT.SigmaEliminationSubstitution.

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
Definition general_high := @tm_sub_retract_square C T.
Definition general_low := @tm_sub_retract_square D U.
Context {Δ_high : C} (σ_high : Hom Δ_high Γ).
Definition branch_high := sigma_elim_branch_sub_resp T σ_high HS.
Definition boundary_independence_high := sigma_elim_branch_sub_boundary T σ_high HS.
Definition boundary_high := sigma_elim_sub_boundary T σ_high HS.
Definition natural_high := sigma_elim_sub T σ_high HS.
Context {Δ_low : D} (σ_low : Hom Δ_low Ξ).
Definition branch_low := sigma_elim_branch_sub_resp U σ_low KS.
Definition boundary_independence_low := sigma_elim_branch_sub_boundary U σ_low KS.
Definition boundary_low := sigma_elim_sub_boundary U σ_low KS.
Definition natural_low := sigma_elim_sub U σ_low KS.
Example retained_high (P : Ty T (Γ ▹[T] S))
    (e : P[σ_high^+[T, S]]Ty[T][(sigma_type_sub T σ_high HS).1.2.1]Ty[T]
      ≈S P[HS.1.2.1]Ty[T][(σ_high^+[T, A])^+[T, B]]Ty[T])
    (b : Tm T (Γ ▹[T] A ▹[T] B) P[HS.1.2.1]Ty[T])
  : sigma_elim_branch_sub_resp T σ_high HS P e b
      = symmetry e ▸[T] b[(σ_high^+[T, A])^+[T, B]]Tm[T].
Proof. reflexivity. Qed.
Example retained_low (P : Ty U (Ξ ▹[U] Z))
    (e : P[σ_low^+[U, Z]]Ty[U][(sigma_type_sub U σ_low KS).1.2.1]Ty[U]
      ≈S P[KS.1.2.1]Ty[U][(σ_low^+[U, X])^+[U, Y]]Ty[U])
    (b : Tm U (Ξ ▹[U] X ▹[U] Y) P[KS.1.2.1]Ty[U])
  : sigma_elim_branch_sub_resp U σ_low KS P e b
      = symmetry e ▸[U] b[(σ_low^+[U, X])^+[U, Y]]Tm[U].
Proof. reflexivity. Qed.
End Levels.
