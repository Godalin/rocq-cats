From Cats Require Import
  Logic.IPC.CCC.Inclusion
  CHL.Simple.Translation
  CHL.Simple.Independent
  Cat.Isomorphism.
From Cats.Set.Category Require Import
  Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_tm_scope.

(** The binder shadows a premise of the same type.
    Translation preserves the older occurrence and the redex. *)

Section Shadowing.
Let A := atom tt.
Let body : (A :: A :: nil) ⊢ᵢ A := weaken A newest.
Let redex : (A :: nil) ⊢ᵢ A := imp_e (imp_i body) newest.

Example image_redex
  : (FragmentProofIso (A :: nil) A).1
      ((FragmentProofIso (A :: nil) A).2.1 redex)
    = redex
  := eq_refl.

Example image_raw
  : (FragmentTreeIso (A :: nil) A).1
      ((FragmentTreeIso (A :: nil) A).2.1 redex)
    = redex
  := eq_refl.

Example keeps_redex
  : (IPCRawIso (A :: nil) A).1 redex
    = (ƛ (# (↑v 𝟘))) · (# 𝟘)
  := eq_refl.

Example reads_redex
  : (IPCProofTermIso (A :: nil) A).2.1 (to_term redex)
    = redex
  := eq_refl.

End Shadowing.

(** The setoid must use the chosen proof equality level. *)

Section Bounds.
Universes b e.
Constraint Set < b, b < e.
Context {B : Type@{b}} (Γ : list (Formula B)) (A : Formula B).

Example distinct_levels
  : ProofS@{b e _} B Γ A ≅[SetCat@{b e _ _}]
    TmS@{b e} (to_context Γ) (to_type A)
  := IPCProofTermIso Γ A.

End Bounds.
