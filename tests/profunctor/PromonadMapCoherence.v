From Cats Require Import Cat.Core Cat.Profunctor.Promonad.MapCoherence.
From CatsTests.profunctor Require Import PromonadMapEquality PromonadMap.
Module Model.
Module M := PromonadMapEquality.Model.
Module E := PromonadMap.Model.
Definition post := promonad_map_eq_post_coherence M.A.B.Q M.A.B.Q M.A.B.Q
  M.A.B.M.H M.A.B.M.H M.A.B.M.H M.double M.pure M.sequencing
  IdN M.id_pure M.id_seq E.M.a.1 (fst E.preservation) (snd E.preservation) M.double_eq.
Definition pre := promonad_map_eq_pre_coherence M.A.B.Q M.A.B.Q M.A.B.Q
  M.A.B.M.H M.A.B.M.H M.A.B.M.H M.double M.pure M.sequencing
  IdN M.id_pure M.id_seq E.M.a.1 (fst E.preservation) (snd E.preservation) M.double_eq.
Definition paste := promonad_map_eq_comp M.A.B.Q M.A.B.Q M.A.B.M.H M.A.B.M.H
  M.double M.pure M.sequencing IdN M.id_pure M.id_seq
  M.double M.pure M.sequencing M.double_eq (symmetry M.double_eq).
Definition F := PromonadMapComposeF M.A.B.Q M.A.B.Q M.A.B.Q
  M.A.B.M.H M.A.B.M.H M.A.B.M.H M.double E.M.a.1
  M.pure M.sequencing (fst E.preservation) (snd E.preservation).
Example arrow_retained (f : M.A.B.Q (tt,tt))
  : @fmap M.K M.K F tt tt f = E.M.a.1 (tt,tt) (M.double (tt,tt) f) := eq_refl.
Example erasure_computes (b : bool) : (@fmap M.K M.K F tt tt M.A.B.M.E.reset) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example sequence_computes (b : bool)
  : (@fmap M.K M.K F tt tt (@comp M.K tt tt tt M.A.B.M.E.reset M.A.B.M.E.flip)) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Model.
