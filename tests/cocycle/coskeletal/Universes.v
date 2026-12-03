From Cats Require Import
  Instance.Set.Simplicial.Cocycle.Coskeletal.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l}).

Definition low_equality_cosk
  : IsCoskeletal (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) 3
  := two_cocycle_IsCoskeletal M.

Definition high_equality_cosk
  : IsCoskeletal (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) 3
  := two_cocycle_IsCoskeletal M.

Definition opposite_low_cosk
  : IsCoskeletal (Z²(N) : Fct (Δ^op) SetCat@{u o _ _}) 3
  := two_cocycle_IsCoskeletal N.

Definition opposite_high_cosk
  : IsCoskeletal (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) 3
  := two_cocycle_IsCoskeletal N.

Context (n : nat)
    (b c : BoundaryS (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) (S (3 + n)))
    (E : b ≈S c).

Example actual_boundary_rewrite
  : @coskeletal_fill_resp _ 3 opposite_high_cosk n b ≈S
      @coskeletal_fill_resp _ 3 opposite_high_cosk n c.
Proof. rewrite E. reflexivity. Qed.

End IndependentSizes.
