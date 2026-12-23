From Stdlib Require Import Bool.
From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.StrengthReflection.
From Cats.Set.Category Require Import
  Core
  Promonad.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import PromonadMonoid.
Local Open Scope ob_scope.
Module Model.
Module B := PromonadMonoid.Model.
Definition P := ConstPromonadOps B.S.C BoolS_Monoid.
Definition HP := PromonadOps_hasPromonadOps P.
Definition SP := ConstPromonadStrength B.S.MC BoolS_Monoid.
Program Definition a : P ⇒ B.Q
  := MakeNat
    {|nt XY := MakeFunS_resp
        {|resp_func x := MakeFunS_resp {|resp_func y := xorb x y|}|}|}
    {|nat_naturality := _|}.
Next Obligation. intros x y. reflexivity. Qed.
Lemma pure (X Y : B.S.C) (f : Hom X Y)
  : a (X,Y) (promonad_pure HP f) ≈S promonad_pure B.M.H f.
Proof. intro z. reflexivity. Qed.
Lemma sequencing (X Y Z : B.S.C) (x : P (X,Y)) (y : P (Y,Z))
  : a (X,Z) (promonad_seq HP x y) ≈S promonad_seq B.M.H (a (X,Y) x) (a (Y,Z) y).
Proof. intro z. destruct x,y,z; reflexivity. Qed.
Definition F := PromonadMapF P B.Q HP B.M.H a pure sequencing.
Definition K := PromonadCompCat P HP.
Lemma faithful : is_faithful F.
Proof. intros X Y x y E. specialize (E false).
  change (xorb x false = xorb y false) in E.
  change (x = y). destruct x,y; cbn in E; congruence. Qed.
Lemma not_full : is_full F → False.
Proof.
  intro H. destruct (H tt tt B.M.E.reset) as [b E]. destruct b.
  - specialize (E false). discriminate E.
  - specialize (E true). discriminate E.
Qed.
Lemma strength
  : is_prof_strength_hom
    (SP := SP)
    (SQ := StrongProf_hasProfStrength B.Q) a.
Proof. intros Z X Y x z. reflexivity. Qed.
Definition reflected := FaithfulPromonadStrength B.S.MC P B.Q HP B.M.H a pure sequencing
  faithful SP (StrongProf_hasProfStrength B.Q) strength B.M.HS.
Definition A := ArrowOfPromonadOps B.S.MC P HP SP reflected.
Example context_computes (b : bool)
  : @arrow_context B.S.C K B.S.MC A (Arrow_hasArrow A) tt tt tt b = b
  := eq_refl.
Example sequence_computes : @promonad_seq B.S.C P HP tt tt tt true true = false := eq_refl.
Example mapped_effect : a (tt,tt) true false = true := eq_refl.
End Model.
