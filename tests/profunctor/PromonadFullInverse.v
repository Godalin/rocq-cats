From Cats Require Import Cat.Core Cat.Profunctor.Promonad.FullInverse.
From CatsTests.profunctor Require Import PromonadInverse PromonadMap.
Module Model.
Module A := PromonadInverse.Model.
Module E := PromonadMap.Model.
Definition full : is_full A.F.
Proof. intros X Y y. exists (A.conjugateN (X,Y) y). exact (A.involutive (X,Y) y). Defined.
Lemma faithful : is_faithful A.F.
Proof.
  intros X Y f g H.
  transitivity (A.conjugateN (X,Y) (A.conjugateN (X,Y) f)).
  - symmetry. exact (A.involutive (X,Y) f).
  - transitivity (A.conjugateN (X,Y) (A.conjugateN (X,Y) g)).
    + apply func_proper. exact H.
    + exact (A.involutive (X,Y) g).
Qed.
Definition H : is_fully_faithful A.F := (full,faithful).
Definition I := PromonadFullIso A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing H.
Definition G := PromonadFullInverseF A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing H.
Definition left := PromonadFullInverseLeftIso A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing H.
Definition right := PromonadFullInverseRightIso A.B.Q A.B.Q A.B.M.H A.B.M.H A.I.1 A.pure A.sequencing H.
Example selected_preimage (f : A.B.Q (tt,tt)) : (I.2 (tt,tt)).1 f = A.conjugateN (tt,tt) f := eq_refl.
Example inverse_reset (b : bool) : (@fmap A.K A.K G tt tt A.B.M.E.reset) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example return_reset (b : bool)
  : (@fmap A.K A.K G tt tt (@fmap A.K A.K A.F tt tt A.B.M.E.reset)) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example inverse_component (b : bool) : (right.2 tt).1 b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma erase_not_full : is_full E.F → False.
Proof. intro Hf. destruct (Hf tt tt E.B.M.E.reset) as [f He]. specialize (He true). discriminate He. Qed.
Lemma erase_not_faithful : is_faithful E.F → False.
Proof.
  intro Hf. assert (Eq : @fmap E.K E.K E.F tt tt E.B.M.E.flip ≈S @fmap E.K E.K E.F tt tt E.B.M.E.reset).
  { intro b. reflexivity. }
  pose proof (Hf tt tt E.B.M.E.flip E.B.M.E.reset Eq) as Hbad.
  specialize (Hbad false). discriminate Hbad.
Qed.
End Model.
