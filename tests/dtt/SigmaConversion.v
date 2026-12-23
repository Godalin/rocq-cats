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
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaConversion.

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
Context {Γ_high : C} {A_high P_high S_high R_high : Ty T Γ_high}
  {B_high : Ty T (Γ_high ▹[T] A_high)} {D_high : Ty T (Γ_high ▹[T] P_high)}
  (HS_high : is_sigma_type T A_high S_high B_high)
  (k_high : Hom (Γ_high ▹[T] P_high) (Γ_high ▹[T] A_high))
  (K_high : is_iso k_high)
  (L_high : context_proj T A_high ∘ k_high ≈ context_proj T P_high)
  (eA_high : P_high ≈S A_high) (eS_high : R_high ≈S S_high)
  (d_high : B_high[eA_high^Ext[T]]Ty[T] ≈S D_high).
Definition sigma_first_iso_high := sigma_first_iso T HS_high k_high K_high.
Definition sigma_first_base_high := sigma_first_base T HS_high k_high K_high L_high.
Definition sigma_type_first_iso_high := sigma_type_first_iso T HS_high k_high K_high L_high.
Definition sigma_first_square_high := sigma_first_square T HS_high k_high K_high.
Definition first_pair_high {Θ : C} := sigma_first_pair T HS_high k_high K_high L_high (Θ := Θ).
Definition sigma_conversion_iso_high := sigma_conversion_iso T HS_high eA_high eS_high d_high.
Definition sigma_conversion_base_high := sigma_conversion_base T HS_high eA_high eS_high d_high.
Definition sigma_type_conv_high := sigma_type_conv T HS_high eA_high eS_high d_high.
Definition sigma_conversion_square_high := sigma_conversion_square T HS_high eA_high eS_high d_high.
Definition sigma_conversion_inverse_square_high := sigma_conversion_inverse_square T HS_high eA_high eS_high d_high.
Definition converted_pair_high {Θ : C} := sigma_type_conv_pair T HS_high eA_high eS_high d_high (Θ := Θ).
Example stored_high : (sigma_type_conv T HS_high eA_high eS_high d_high).1
  = sigma_conversion_iso T HS_high eA_high eS_high d_high.
Proof. reflexivity. Qed.
Context {Γ_low : D} {A_low P_low S_low R_low : Ty U Γ_low}
  {B_low : Ty U (Γ_low ▹[U] A_low)} {D_low : Ty U (Γ_low ▹[U] P_low)}
  (HS_low : is_sigma_type U A_low S_low B_low)
  (k_low : Hom (Γ_low ▹[U] P_low) (Γ_low ▹[U] A_low))
  (K_low : is_iso k_low)
  (L_low : context_proj U A_low ∘ k_low ≈ context_proj U P_low)
  (eA_low : P_low ≈S A_low) (eS_low : R_low ≈S S_low)
  (d_low : B_low[eA_low^Ext[U]]Ty[U] ≈S D_low).
Definition sigma_first_iso_low := sigma_first_iso U HS_low k_low K_low.
Definition sigma_first_base_low := sigma_first_base U HS_low k_low K_low L_low.
Definition sigma_type_first_iso_low := sigma_type_first_iso U HS_low k_low K_low L_low.
Definition sigma_first_square_low := sigma_first_square U HS_low k_low K_low.
Definition first_pair_low {Θ : D} := sigma_first_pair U HS_low k_low K_low L_low (Θ := Θ).
Definition sigma_conversion_iso_low := sigma_conversion_iso U HS_low eA_low eS_low d_low.
Definition sigma_conversion_base_low := sigma_conversion_base U HS_low eA_low eS_low d_low.
Definition sigma_type_conv_low := sigma_type_conv U HS_low eA_low eS_low d_low.
Definition sigma_conversion_square_low := sigma_conversion_square U HS_low eA_low eS_low d_low.
Definition sigma_conversion_inverse_square_low := sigma_conversion_inverse_square U HS_low eA_low eS_low d_low.
Definition converted_pair_low {Θ : D} := sigma_type_conv_pair U HS_low eA_low eS_low d_low (Θ := Θ).
Example stored_low : (sigma_type_conv U HS_low eA_low eS_low d_low).1
  = sigma_conversion_iso U HS_low eA_low eS_low d_low.
Proof. reflexivity. Qed.
End Levels.
