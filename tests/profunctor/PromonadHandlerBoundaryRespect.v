From Cats Require Import Cat.Core Cat.Profunctor.Promonad.ConjugationHandlerRespect.
From CatsTests.profunctor Require Import PromonadConjugationRespect.
Module Model.
Module M := PromonadConjugationRespect.Model.M.
Module R := PromonadConjugationRespect.Model.
Definition b := R.N.
Definition bu := promonad_conjugate_pure M.P M.P M.H M.H IdN M.pure M.sequencing R.D.
Definition bm := promonad_conjugate_seq M.P M.P M.H M.H IdN M.pure M.sequencing R.D.
Definition A := promonad_conjugate_respect M.P M.P M.H M.H IdN IdN
  M.pure M.sequencing M.pure M.sequencing M.E R.D (reflexivity IdN) R.boundary_eq.
Definition left := PromonadHandlerBoundaryIso M.P M.P M.H M.H M.aE M.HuE M.HmE M.E.
Definition right := PromonadHandlerBoundaryIso M.P M.P M.H M.H b bu bm R.D.
Definition forward := promonad_handler_boundary_respect M.P M.P M.H M.H M.aE b
  M.HuE M.HmE bu bm M.E R.D A R.boundary_eq.
Definition backward := promonad_handler_boundary_inverse_respect M.P M.P M.H M.H M.aE b
  M.HuE M.HmE bu bm M.E R.D A R.boundary_eq.
Definition comparison := PromonadHandlerConjugateRespectIso M.P M.P M.H M.H M.aE b
  M.HuE M.HmE bu bm M.E R.D A R.boundary_eq.
Example left_native : left.1 tt (false,false) = (true,false) := eq_refl.
Example right_native : right.1 tt (false,false) = (true,false) := eq_refl.
Example inverse_native : (right.2 tt).1 (false,false) = (true,false) := eq_refl.
Example comparison_inverse (s : M.State) : (comparison.2 tt).1 s = s := eq_refl.
Example different_effects : right.1 tt (false,false) <> M.reset (false,false).
Proof. discriminate. Qed.
End Model.
