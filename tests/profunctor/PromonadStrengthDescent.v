From Cats Require Import
  Algebra.Monoid.Category
  Cat.Core
  Cat.Profunctor.Promonad.StrengthDescent.
From Cats.Set.Category Require Import
  Core
  Terminal
  Promonad.
From CatsTests.profunctor Require Import PromonadMonoid.
Local Open Scope ob_scope.
Module Model.
Module B := PromonadMonoid.Model.
Definition M := EndMonoid ((SetCat@{Set Set _ _})^op) (UnitS@{Set Set}).
Definition Q := ConstPromonadOps B.S.C M.
Definition HQ := PromonadOps_hasPromonadOps Q.
Definition SQ := ConstPromonadStrength B.S.MC M.
Program Definition a : B.Q ⇒ Q := MakeNat
  {|nt XY := MakeFunS_resp {|resp_func _ := @id_resp UnitS|}|}
  {|nat_naturality := _|}.
Next Obligation. intros f g E v. exact tt. Qed.
Next Obligation. intros x v. exact tt. Qed.
Lemma pure (X Y : B.S.C) (f : Hom X Y)
  : a (X,Y) (promonad_pure B.M.H f) ≈S promonad_pure HQ f.
Proof. intro u. exact tt. Qed.
Lemma sequencing (X Y Z : B.S.C) (x : B.Q (X,Y)) (y : B.Q (Y,Z))
  : a (X,Z) (promonad_seq B.M.H x y) ≈S promonad_seq HQ (a (X,Y) x) (a (Y,Z) y).
Proof. intro u. exact tt. Qed.
Definition F := PromonadMapF B.Q Q B.M.H HQ a pure sequencing.
Definition PK := PromonadCompCat B.Q B.M.H.
Definition K := PromonadCompCat Q HQ.
Definition full (seed : B.Q (tt,tt)) : is_full F.
Proof. intros X Y y. exists seed. intro u. exact tt. Defined.
Lemma not_faithful : is_faithful F → False.
Proof.
  intro H. assert (E : @fmap PK K F tt tt B.M.E.flip ≈S @fmap PK K F tt tt B.M.E.reset).
  { intro u. exact tt. }
  pose proof (H tt tt B.M.E.flip B.M.E.reset E) as Ebad.
  specialize (Ebad false). discriminate Ebad.
Qed.
Lemma strength
  : is_prof_strength_hom
    (SP := StrongProf_hasProfStrength B.Q)
    (SQ := SQ) a.
Proof. intros Z X Y x u. exact tt. Qed.
Definition descended seed := FullPromonadStrength B.S.MC B.Q Q B.M.H HQ a pure sequencing
  (StrongProf_hasProfStrength B.Q) SQ strength B.M.HS (full seed).
Definition A seed := ArrowOfPromonadOps B.S.MC Q HQ SQ (descended seed).
Example context_computes seed (f : Q (tt,tt))
  : @arrow_context B.S.C K B.S.MC (A seed)
    (Arrow_hasArrow (A seed)) tt tt tt f
    = f
  := eq_refl.
Example selected_preimage seed (y : Q (tt,tt)) : (full seed tt tt y).1 = seed := eq_refl.
Example different_choices (y : Q (tt,tt))
  : (full B.M.E.flip tt tt y).1 false <> (full B.M.E.reset tt tt y).1 false.
Proof. discriminate. Qed.
End Model.
