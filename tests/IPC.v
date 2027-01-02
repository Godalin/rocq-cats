From Cats Require Import
  Logic.IPC.CCC.Conservativity
  Logic.IPC.CCC.Universal
  Cat.Core
  Cat.CCC.Core
  Cat.Terminal
  Cat.CCC.Model
  Data.Bool.Group.
From Cats.Set.Category Require Import
  Core
  CCC.

#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope list_scope.

(** A proof in full IPC may leave the fragment. *)

Section Detour.
Let P := atom tt.
Let d : (P :: nil) ⊢ᵢ P := newest.

Definition detour
  : IPC.Core.Deriv (embed_context (P :: nil)) (embed_formula P)
  := IPC.Core.and_l (IPC.Core.and_i (embed_deriv d)
       (IPC.Core.or_l (B := IPC.Core.truth) IPC.Core.truth_i)).

Example recover_atom
  : snd (ipc_conservative (P :: nil) P) detour = d
  := eq_refl.

End Detour.

(** Two projections at the same sequent remain distinct. *)

Section Projections.
Let A := atom tt.
Let AA := conjF A A.
Let l : ProofArrow AA A := and_l newest.
Let r : ProofArrow AA A := and_r newest.
Let v : unit → SetCat_CCC := λ _, BoolS.

Example projections_distinct
  : ProofEq l r → Empty_set.
Proof.
  intro h.
  pose proof (proof_sound v h _ (single_env v AA) (true, false))
    as e.
  change (true = false) in e. discriminate.
Qed.

Example cut_under_intro
  : proof_cut (imp_i (weaken newest)) l
    = imp_i (weaken (B := A) l)
  := eq_refl.

End Projections.

(** The atom, proof equality and law levels may differ. *)

Section Bounds.
Universes b e l.
Constraint Set < b, b < e, e < l.
Context (B : Type@{b}).

Example independent_levels
  : @is_initial (CCCModelCat B)
      (ProofModel B : CCCModel@{b l b b e} B)
  := ProofModel_initial B.

End Bounds.
