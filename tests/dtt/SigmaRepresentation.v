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
  DTT.SigmaRepresentation.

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
  (HS_high : is_sigma_type T A_high S_high B_high)
  (HU_high : @is_sigma_universal_pair _ T HC Γ_high A_high S_high B_high).
Definition generic_high := sigma_universal_pair T HS_high.
Definition candidate_high := sigma_type_of_universal_pair T HU_high.
Definition forward_high := sigma_universal_pair_forward T HS_high.
Definition inverse_high := sigma_universal_pair_inverse T HS_high.
Definition roundtrip_high := sigma_universal_pair_roundtrip T HU_high.
Definition criterion_high := @sigma_iff_universal_pair _ T HC Γ_high A_high S_high B_high.
Definition generic_square_high := context_universal_element_square T S_high HU_high.1 (fst HU_high.2).
Definition generic_iso_high := context_iso_of_universal_element T S_high HU_high.1 (fst HU_high.2).
Example stored_mediator_high {Δ : C} (v : ContextPairS T S_high Δ)
  : ((fst generic_high.2) Δ v).1 = HS_high.1.1 ∘ ⟨v.1; v.2⟩[T, S_high].
Proof. reflexivity. Qed.
Context {Γ_low : D} {A_low S_low : Ty U Γ_low}
  {B_low : Ty U (Γ_low ▹[U] A_low)}
  (HS_low : is_sigma_type U A_low S_low B_low)
  (HU_low : @is_sigma_universal_pair _ U KC Γ_low A_low S_low B_low).
Definition generic_low := sigma_universal_pair U HS_low.
Definition candidate_low := sigma_type_of_universal_pair U HU_low.
Definition forward_low := sigma_universal_pair_forward U HS_low.
Definition inverse_low := sigma_universal_pair_inverse U HS_low.
Definition roundtrip_low := sigma_universal_pair_roundtrip U HU_low.
Definition criterion_low := @sigma_iff_universal_pair _ U KC Γ_low A_low S_low B_low.
Definition generic_square_low := context_universal_element_square U S_low HU_low.1 (fst HU_low.2).
Definition generic_iso_low := context_iso_of_universal_element U S_low HU_low.1 (fst HU_low.2).
Example stored_mediator_low {Δ : D} (v : ContextPairS U S_low Δ)
  : ((fst generic_low.2) Δ v).1 = HS_low.1.1 ∘ ⟨v.1; v.2⟩[U, S_low].
Proof. reflexivity. Qed.
End Levels.
