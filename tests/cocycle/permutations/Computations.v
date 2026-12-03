From Cats Require Import Instance.Bool.CocyclePermutations.

Definition TripleTriangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, false), false).

Example swap12_keeps_inverse : bool_triple_swap12_equivalence.1 = BoolTripleSwap12N.
Proof. reflexivity. Qed.
Example swap23_keeps_inverse : bool_triple_swap23_equivalence.1 = BoolTripleSwap23N.
Proof. reflexivity. Qed.
Example cycle_keeps_reverse_order
  : bool_triple_cycle_equivalence.1 = BoolTripleSwap12N ∘Nv BoolTripleSwap23N.
Proof. reflexivity. Qed.

Example noncommuting_values
  : (two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
        ((BoolTripleSwap23N ∘Nv BoolTripleSwap12N) 2 TripleTriangle),
      two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
        ((BoolTripleSwap12N ∘Nv BoolTripleSwap23N) 2 TripleTriangle))
      = (((false, false), true), ((false, true), false)).
Proof. reflexivity. Qed.

Example cycle_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (bool_triple_cycle_equivalence.1 2 TripleTriangle) = ((false, true), false).
Proof. reflexivity. Qed.

Example composite_cylinder_computes (t : Δ[1] 2)
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (HomotopyToHom (fst bool_triple_cycle_equivalence.2) 2 (TripleTriangle, t))
      = ((true, false), false).
Proof. reflexivity. Qed.

Example braid_rewrites (c : BoolTripleCocycleModel 2)
  : (BoolTripleSwap12N ∘Nv (BoolTripleSwap23N ∘Nv BoolTripleSwap12N)) 2 c ≈S
      (BoolTripleSwap23N ∘Nv (BoolTripleSwap12N ∘Nv BoolTripleSwap23N)) 2 c.
Proof. exact (bool_triple_swap_braid 2 c). Qed.
Definition genuinely_noncommuting_classes := bool_triple_swaps_not_homotopy_commute.
