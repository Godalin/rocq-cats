From Cats Require Import Cat.Core Cat.Profunctor.Promonad.ConjugationHandlerCoherence.
From CatsTests.profunctor Require Import PromonadConjugationCoherence.
Module Model.
Module M := PromonadConjugationCoherence.Model.
Definition b := PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing M.D.
Definition bu := promonad_conjugate_pure M.P M.P M.H M.H IdN M.pure M.sequencing M.D.
Definition bm := promonad_conjugate_seq M.P M.P M.H M.H IdN M.pure M.sequencing M.D.
Definition source := PromonadBoundaryComp M.P M.H M.E M.D.
Definition mapped := PromonadHandlerBoundaryIso M.P M.P M.H M.H b bu bm source.
Definition composition := promonad_handler_boundary_comp M.P M.P M.H M.H b bu bm M.E M.D.
Definition inverse_composition := promonad_handler_boundary_comp_inverse M.P M.P M.H M.H b bu bm M.E M.D.
Definition inverse_mapping := promonad_handler_boundary_inv M.P M.P M.H M.H b bu bm M.E.
Example ordered_forward : mapped.1 tt (false,false) = (false,true) := eq_refl.
Example ordered_inverse : (mapped.2 tt).1 (false,false) = (true,false) := eq_refl.
Example order_matters : mapped.1 tt (false,false) <> (mapped.2 tt).1 (false,false).
Proof. discriminate. Qed.
Definition Hcu := promonad_map_comp_pure M.P M.P M.P M.H M.H M.H b M.aE bu M.HuE.
Definition Hcm := promonad_map_comp_seq M.P M.P M.P M.H M.H M.H b M.aE bm M.HmE.
Definition iterated := PromonadHandlerBoundaryIso M.P M.P M.H M.H M.aE M.HuE M.HmE
  (PromonadHandlerBoundaryIso M.P M.P M.H M.H b bu bm M.D).
Definition direct := PromonadHandlerBoundaryIso M.P M.P M.H M.H (M.aE ∘Nv b) Hcu Hcm M.D.
Definition fusion := promonad_handler_boundary_fusion M.P M.P M.P M.H M.H M.H b M.aE bu bm M.HuE M.HmE M.D.
Definition inverse_fusion := promonad_handler_inverse_fusion M.P M.P M.P M.H M.H M.H b M.aE bu bm M.HuE M.HmE M.D.
Example nested_image (s : M.State) : iterated.1 tt s = direct.1 tt s := eq_refl.
Example nested_inverse (s : M.State) : (iterated.2 tt).1 s = (direct.2 tt).1 s := eq_refl.
Example fused_value : direct.1 tt (false,false) = (true,true) := eq_refl.
Example handlers_do_not_commute : M.aE (tt,tt) (b (tt,tt) M.reset) (false,false) <>
  b (tt,tt) (M.aE (tt,tt) M.reset) (false,false).
Proof. discriminate. Qed.
End Model.
