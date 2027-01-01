From Cats Require Import
  CHL.Simple.Theory.Recursion
  DomainTheory.Recursion
  Data.Nat.Domain.

(* Even with the unfolding axiom, equal reachability does
   not force equality of arrows. Use a concrete domain. *)

#[local]
Definition A := ty_base tt.

Example recursive_projections
  : ¬ ExprEq (FixTheory unit)
      (@e_fst (FixSignature unit) A A)
      (@e_snd (FixSignature unit) A A).
Proof.
  apply (fix_projections_distinct (λ _ : unit, NatDomain)
    (λ _, NatDomain_HasBottom) tt
    (finite_stage 0) (finite_stage 1%nat)).
  intro h. symmetry in h.
  exact (leq_of_equiv _ _ h 1%nat (nat_le_refl _)).
Qed.
