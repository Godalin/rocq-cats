From Cats Require Import Cat.Core Cat.Profunctor.Promonad.ConjugationFixed.
From CatsTests.profunctor Require Import PromonadConjugationCoherence.
Module Model.
Module M := PromonadConjugationCoherence.Model.
Program Definition erase : M.P ⇒ M.P := MakeNat
  {|nt XY := MakeFunS_resp {|resp_func _ := @id_resp M.State|}|}
  {|nat_naturality := _|}.
Next Obligation. intros f g E [x y]. split; reflexivity. Qed.
Next Obligation. intros x [s t]. split; reflexivity. Qed.
Lemma pure (X Y : M.S.C) (f : Hom X Y)
  : erase (X,Y) (promonad_pure M.H f) ≈S promonad_pure M.H f.
Proof. intros [x y]. split; reflexivity. Qed.
Lemma sequencing (X Y Z : M.S.C) (x : M.P (X,Y)) (y : M.P (Y,Z))
  : erase (X,Z) (promonad_seq M.H x y) ≈S promonad_seq M.H (erase (X,Y) x) (erase (Y,Z) y).
Proof. intros [s t]. split; reflexivity. Qed.
Lemma fixed : PromonadConjugateN M.P M.P M.H M.H erase pure sequencing M.E ≈N erase.
Proof.
  apply (snd (promonad_conjugate_fixed_iff M.P M.P M.H M.H erase pure sequencing M.E)).
  intros X Y f [s t]. split; reflexivity.
Qed.
Definition auto := PromonadFixedBoundaryIso M.P M.P M.H M.H erase pure sequencing M.E fixed.
Definition restriction := promonad_fixed_boundary_pure M.P M.P M.H M.H erase pure sequencing M.E fixed.
Definition criterion := promonad_conjugate_extension_iff M.P M.P M.H M.H erase pure sequencing M.E.
Example original_component (s : M.State) : auto.1 tt s = M.flip1 s := eq_refl.
Example original_inverse (s : M.State) : (auto.2 tt).1 s = M.flip1 s := eq_refl.
Example nonidentity : auto.1 tt (false,false) <> (false,false).
Proof. discriminate. Qed.
Lemma identity_handler_not_fixed
  : (PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing M.E ≈N IdN) → False.
Proof.
  intro H. specialize (H (tt,tt) M.reset (false,false)).
  destruct H as [Hx Hy]. discriminate Hx.
Qed.
End Model.
