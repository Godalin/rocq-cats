From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.Inverse.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import PromonadMonoid.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** Conjugation by Boolean flip is a nonidentity automorphism of the
    noncommuting effect monoid; its selected inverse is that same map. *)
Module Model.
Module B := PromonadMonoid.Model.
Program Definition conjugateN : B.Q ⇒ B.Q
  := MakeNat
    {|nt XY := MakeFunS_resp {|resp_func f := B.M.E.flip ∘r f ∘r B.M.E.flip|}|}
    {|nat_naturality := _|}.
Next Obligation. intros f g E b. cbn. rewrite (E (negb b)). reflexivity. Qed.
Next Obligation. intros x b. reflexivity. Qed.
Lemma involutive (XY : B.S.C * B.S.C) (f : B.Q XY)
  : conjugateN XY (conjugateN XY f) ≈S f.
Proof. intro b. cbn. rewrite !Bool.negb_involutive. reflexivity. Qed.
Definition I : B.Q ≅N B.Q.
Proof.
  exists conjugateN. intro XY. exists (conjugateN XY).
  split; intro f; exact (involutive XY f).
Defined.
Lemma pure (X Y : B.S.C) (f : Hom X Y)
  : I.1 (X,Y) (promonad_pure B.M.H f) ≈S promonad_pure B.M.H f.
Proof. intro b. cbn. apply Bool.negb_involutive. Qed.
Lemma sequencing (X Y Z : B.S.C) (x : B.Q (X,Y)) (y : B.Q (Y,Z))
  : I.1 (X,Z) (promonad_seq B.M.H x y) ≈S
      promonad_seq B.M.H (I.1 (X,Y) x) (I.1 (Y,Z) y).
Proof. intro b. cbn. rewrite Bool.negb_involutive. reflexivity. Qed.
Definition F := PromonadMapF B.Q B.Q B.M.H B.M.H I.1 pure sequencing.
Definition G := PromonadMapF B.Q B.Q B.M.H B.M.H (I.1 ^-1N I.2)
  (promonad_inverse_pure B.Q B.Q B.M.H B.M.H I pure)
  (promonad_inverse_seq B.Q B.Q B.M.H B.M.H I sequencing).
Definition K := PromonadCompCat B.Q B.M.H.
Definition L := PromonadMapInverseLeftIso B.Q B.Q B.M.H B.M.H I pure sequencing.
Definition R := PromonadMapInverseRightIso B.Q B.Q B.M.H B.M.H I pure sequencing.
Example selected_inverse : (I.2 (tt,tt)).1 = conjugateN (tt,tt) := eq_refl.
Example changes_reset (b : bool) : (@fmap K K F tt tt B.M.E.reset) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example return_reset (b : bool) : (@fmap K K G tt tt (@fmap K K F tt tt B.M.E.reset)) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example left_component (b : bool) : L.1 tt b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example right_inverse_component (b : bool) : ((R.2 tt).1) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma strength
  : is_prof_strength_hom
    (SP := StrongProf_hasProfStrength B.Q)
    (SQ := StrongProf_hasProfStrength B.Q) I.1.
Proof. intros Z X Y f b. reflexivity. Qed.
Definition inverse_strength := @prof_strength_hom_inverse B.S.C B.S.MC B.Q B.Q
  (StrongProf_hasProfStrength B.Q)
    (StrongProf_hasProfStrength B.Q) I.1 strength I.2.
Definition inverse_context := @promonad_map_context B.S.C B.S.MC B.Q B.Q B.M.H B.M.H
  (I.1 ^-1N I.2) (promonad_inverse_pure B.Q B.Q B.M.H B.M.H I pure)
  (promonad_inverse_seq B.Q B.Q B.M.H B.M.H I sequencing)
  (StrongProf_hasProfStrength B.Q)
    (StrongProf_hasProfStrength B.Q) B.M.HS B.M.HS inverse_strength.
End Model.
