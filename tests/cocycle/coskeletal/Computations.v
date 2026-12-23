From Cats Require Import Data.Bool.CocycleCoskeletal.
From Cats.Set.Simplicial Require Import Cocycle.Finite.

Local Open Scope ordinal_scope.

Fail Definition no_automatic_cosk : IsCoskeletal BoolCocycleModel 3
  := ltac:(typeclasses eauto).

Definition FourSimplex : BoolCocycleModel 4
  := {|lower := (PentachoronTwoCocycle (M := BoolS_Monoid))
      true false false true true false false false false false
      eq_refl eq_refl eq_refl eq_refl eq_refl|}.

Definition ReconstructedFour : BoolCocycleModel 4
  := @coskeletal_fill_resp _ 3 BoolCocycleModel_IsCoskeletal 0
      (FourSimplex↾∂[BoolCocycleModel; 4]).

Example reconstructed_triangle_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (BoolCocycleModel[δ[3; fin_first⁺⁺⁺⁺] ∘F δ[2; fin_first⁺⁺⁺]]Δ
        ReconstructedFour) = true.
Proof. reflexivity. Qed.

Example reconstructed_other_triangle_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (BoolCocycleModel[δ[3; fin_first] ∘F δ[2; fin_first]]Δ
        ReconstructedFour) = false.
Proof. reflexivity. Qed.

Example reconstructed_entire_simplex
  : ReconstructedFour ≈S FourSimplex.
Proof.
  symmetry. apply (that (@coskeletal_boundary_universal _ 3
    BoolCocycleModel_IsCoskeletal 0
      (FourSimplex↾∂[BoolCocycleModel; 4])).2).
  unfold is_boundary_filler. reflexivity.
Qed.

Example obstructed_coefficients
  : (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (face∂[fin_first] BoolObstructedBoundary),
      two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (face∂[fin_first⁺] BoolObstructedBoundary),
      two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (face∂[fin_first⁺⁺] BoolObstructedBoundary),
      two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        (face∂[fin_first⁺⁺⁺] BoolObstructedBoundary))
      = (true, false, false, false).
Proof. reflexivity. Qed.

Definition sharp_cutoff : ¬ IsCoskeletal BoolCocycleModel 2
  := bool_cocycle_not_two_coskeletal.

Definition FiveSimplex : BoolCocycleModel 5
  := s[BoolCocycleModel; 4; fin_first] FourSimplex.

Definition ReconstructedFive : BoolCocycleModel 5
  := @coskeletal_fill_resp _ 3 BoolCocycleModel_IsCoskeletal 1
      (FiveSimplex↾∂[BoolCocycleModel; 5]).

Example next_dimension_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (BoolCocycleModel[δ[3; fin_first⁺⁺⁺⁺] ∘F δ[2; fin_first⁺⁺⁺]]Δ
        (d[BoolCocycleModel; 4; fin_first] ReconstructedFive)) = true.
Proof. reflexivity. Qed.
