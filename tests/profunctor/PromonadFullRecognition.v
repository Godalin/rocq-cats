From Cats Require Import Cat.Core Cat.Profunctor.Promonad.FullRecognition.
From CatsTests.profunctor Require Import PromonadFullInverse.
Module Model.
Module M := PromonadFullInverse.Model.
Module A := M.A.
Definition H := PromonadMapFullyFaithful A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing A.I.2.
Definition I := PromonadFullIso A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing H.
Definition compare := PromonadFullInverseCompareIso A.B.Q A.B.Q A.B.M.H A.B.M.H
  A.I.1 A.pure A.sequencing M.H A.I.2.
Example retains_inverse (f : A.B.Q (tt,tt))
  : (fst H tt tt f).1 = (A.I.2 (tt,tt)).1 f := eq_refl.
Example recovered_inverse (f : A.B.Q (tt,tt))
  : (I.2 (tt,tt)).1 f = (A.I.2 (tt,tt)).1 f := eq_refl.
Example comparison_inverse (b : bool) : (compare.2 tt).1 b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example nonidentity : (I.2 (tt,tt)).1 A.B.M.E.reset true <> A.B.M.E.reset true.
Proof. vm_compute; discriminate. Qed.
Definition recognition := promonad_map_fully_faithful_iff A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing.
End Model.
