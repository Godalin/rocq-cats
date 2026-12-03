From Cats Require Import Cat.Core Cat.Profunctor.Promonad.ConjugationRespect
  Cat.Profunctor.Promonad.ConjugationCoherence.
From CatsTests.profunctor Require Import PromonadConjugationCoherence.
Module Model.
Module M := PromonadConjugationCoherence.Model.
Definition D := PromonadBoundaryComp M.P M.H M.E (PromonadBoundaryComp M.P M.H M.D M.D).
Lemma boundary_eq : M.E.1 ≈N D.1.
Proof. intros X [x y]. split; reflexivity. Qed.
Definition compare := PromonadConjugateRespectIso M.P M.P M.H M.H IdN IdN
  M.pure M.sequencing M.pure M.sequencing M.E D (reflexivity IdN) boundary_eq.
Definition square := promonad_conjugate_respect_square M.P M.P M.H M.H IdN IdN
  M.pure M.sequencing M.pure M.sequencing M.E D (reflexivity IdN) boundary_eq.
Definition inverse_eq := promonad_conjugate_boundary_inverse_eq M.P M.H M.E D boundary_eq.
Definition N := PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing D.
Example factored_reset : N (tt,tt) M.reset (false,false) = (true,false) := eq_refl.
Example original_reset : M.aE (tt,tt) M.reset (false,false) = (true,false) := eq_refl.
Example comparison_inverse (s : M.State) : (compare.2 tt).1 s = s := eq_refl.
Example boundary_retained (s : M.State) : D.1 tt s = M.flip1 s := eq_refl.
End Model.
