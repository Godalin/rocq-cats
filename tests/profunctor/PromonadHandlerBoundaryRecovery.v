From Cats Require Import Cat.Core Cat.Profunctor.Promonad.ConjugationHandlerRecovery.
From CatsTests.profunctor Require Import PromonadConjugationHandlerCoherence.
Module Model.
Module M := PromonadConjugationHandlerCoherence.Model.M.
Module H := PromonadConjugationHandlerCoherence.Model.
Lemma retraction : (H.b ∘Nv H.b) ≈N IdN.
Proof.
  intros [X Y] x z. change (bool * bool)%type in z. destruct z as [s t].
  change (M.swap (M.swap (x (s,t))) ≈S x (s,t)).
  destruct (x (s,t)); reflexivity.
Qed.
Definition first := PromonadHandlerBoundaryIso M.P M.P M.H M.H H.b H.bu H.bm M.E.
Definition recovered := PromonadHandlerBoundaryIso M.P M.P M.H M.H H.b H.bu H.bm first.
Definition forward := promonad_handler_boundary_recover M.P M.P M.H M.H H.b H.b H.bu H.bm H.bu H.bm retraction M.E.
Definition backward := promonad_handler_inverse_recover M.P M.P M.H M.H H.b H.b H.bu H.bm H.bu H.bm retraction M.E.
Definition reflection := promonad_handler_boundary_retract_iff M.P M.P M.H M.H H.b H.b H.bu H.bm retraction M.E M.D.
Definition comparison := PromonadHandlerConjugateRecoveryIso M.P M.P M.H M.H H.b H.b H.bu H.bm H.bu H.bm retraction M.E
  M.P M.H IdN M.pure M.sequencing.
Definition recovered_map := PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing recovered.
Example first_native : first.1 tt (false,false) = (false,true) := eq_refl.
Example recovered_native : recovered.1 tt (false,false) = (true,false) := eq_refl.
Example inverse_native : (recovered.2 tt).1 (false,false) = (true,false) := eq_refl.
Example recovered_effect : recovered_map (tt,tt) M.reset (false,false) = (true,false) := eq_refl.
Example comparison_inverse (s : M.State) : (comparison.2 tt).1 s = s := eq_refl.
Example intermediate_not_recovered : first.1 tt (false,false) <> recovered.1 tt (false,false).
Proof. discriminate. Qed.
End Model.
