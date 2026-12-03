From Cats Require Import Instance.Set.Simplicial.Cocycle.EquivariantAction
  Instance.Bool.CocycleAutomorphismTransport.
Definition E := cocycle_aut_action_transport_iso
  BoolTripleSwap12N bool_triple_swap12_equivalence.
Example forward_component
  : E.1 tt ((true, false), false) = ((false, true), false).
Proof. reflexivity. Qed.
Example stored_reverse_component
  : (E.2 tt).1 ((true, false), false) = ((false, true), false).
Proof. reflexivity. Qed.
Example roundtrip_component
  : (E.2 tt).1 (E.1 tt ((true, false), false)) = ((true, false), false).
Proof. reflexivity. Qed.
Example equivariance_at_noncommuting_generator
  : E.1 tt (@fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap23Aut ((true, true), false))
      = ((false, true), true).
Proof. reflexivity. Qed.
Example transported_side
  : @fmap _ _ BoolTripleAutActionF tt tt
      (@fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut)
        (E.1 tt ((true, true), false)) = ((false, true), true).
Proof. reflexivity. Qed.
Fail Definition wrong_reverse_component
  : (E.2 tt).1 ((true, false), false) = ((true, false), false) := eq_refl.

Example actual_naturality (f : BoolTripleAutGroup)
  : E.1 tt ∘ @fmap _ _ BoolTripleAutActionF tt tt f ≈
      @fmap _ _ BoolTripleAutActionF tt tt
        (@fmap _ _ BoolTripleAutSwapTransportF tt tt f) ∘ E.1 tt.
Proof. exact (@nat_naturality _ _ _ _ E.1 tt tt f). Qed.
