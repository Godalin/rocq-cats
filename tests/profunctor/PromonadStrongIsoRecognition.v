From Cats Require Import Cat.Core Cat.Profunctor.Promonad.StrongIsoRecognition.
From CatsTests.profunctor Require Import PromonadStrongFullInverse.
Module Model.
Module M := PromonadStrongFullInverse.Model.
Module A := M.A.
Definition H := StrongPromonadMonoidFullyFaithful A.B.S.MC A.B.S.HC A.B.Q A.B.Q
  A.B.M.H A.B.M.H M.a A.pure A.sequencing A.B.M.HS A.B.M.HS M.iso.1.2 M.iso.2.
Definition comparison := strong_promonad_monoid_inverse_compare A.B.S.MC A.B.S.HC A.B.Q A.B.Q
  A.B.M.H A.B.M.H M.a A.pure A.sequencing A.B.M.HS A.B.M.HS M.iso.1.2 M.iso.2.
Definition recognition := strong_promonad_monoid_iso_iff A.B.S.MC A.B.S.HC A.B.Q A.B.Q
  A.B.M.H A.B.M.H M.a A.pure A.sequencing A.B.M.HS A.B.M.HS M.iso.1.2.
Example original_inverse (f : A.B.Q (tt,tt))
  : (fst H tt tt f).1 = (((M.iso.2).1).1).1 (tt,tt) f := eq_refl.
Definition recovered := StrongPromonadFullInverseMap A.B.S.MC A.B.Q A.B.Q
  A.B.M.H A.B.M.H M.a A.pure A.sequencing H.
Example original_recovered (f : A.B.Q (tt,tt))
  : recovered.1 (tt,tt) f = (((M.iso.2).1).1).1 (tt,tt) f := eq_refl.
Example reset_computes : recovered.1 (tt,tt) A.B.M.E.reset true = true := eq_refl.
End Model.
