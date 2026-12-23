From Stdlib Require Import Bool.
From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.ConjugationCoherence
  Algebra.Monoid.Category.
From Cats.Set.Category Require Import
  Core
  Product
  Promonad.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import StrongCoherence.
Local Open Scope ob_scope.
Module Model.
Module S := SmallModel.
Definition State := BoolS ×S BoolS.
Definition M := EndMonoid ((SetCat@{Set Set _ _})^op) State.
Definition P := ConstPromonadOps S.C M.
Definition H := PromonadOps_hasPromonadOps P.
Definition K := PromonadCompCat P H.
Program Definition flip1 : State →r State := MakeFunS_resp
  {|resp_func xy := (negb (fst xy),snd xy)|}.
Next Obligation. intros [x y] [x' y'] [Ex Ey]. cbn in *. subst. split; reflexivity. Qed.
Program Definition swap : State →r State := MakeFunS_resp
  {|resp_func xy := (snd xy,fst xy)|}.
Next Obligation. intros [x y] [x' y'] [Ex Ey]. cbn in *. subst. split; reflexivity. Qed.
Program Definition flipN : PromonadPureF P H ⇒ PromonadPureF P H := MakeNat
  {|nt X := flip1|}
  {|nat_naturality := _|}.
Next Obligation. intros [x y]. split; reflexivity. Qed.
Program Definition swapN : PromonadPureF P H ⇒ PromonadPureF P H := MakeNat
  {|nt X := swap|}
  {|nat_naturality := _|}.
Next Obligation. intros [x y]. split; reflexivity. Qed.
Definition E : PromonadPureF P H ≅N PromonadPureF P H.
Proof. exists flipN. intro X. exists flip1. split; intros [x y]; destruct x,y; split; reflexivity. Defined.
Definition D : PromonadPureF P H ≅N PromonadPureF P H.
Proof. exists swapN. intro X. exists swap. split; intros [x y]; destruct x,y; split; reflexivity. Defined.
Definition pure (X Y : S.C) (f : Hom X Y)
  := reflexivity (R := carrier_equiv (P (X,Y))) (promonad_pure H f).
Definition sequencing (X Y Z : S.C) (x : P (X,Y)) (y : P (Y,Z))
  := reflexivity (R := carrier_equiv (P (X,Z))) (promonad_seq H x y).
Definition aE := PromonadConjugateN P P H H IdN pure sequencing E.
Definition HuE := promonad_conjugate_pure P P H H IdN pure sequencing E.
Definition HmE := promonad_conjugate_seq P P H H IdN pure sequencing E.
Definition twice := PromonadConjugateN P P H H aE HuE HmE D.
Definition combined := PromonadBoundaryComp P H E D.
Definition direct := PromonadConjugateN P P H H IdN pure sequencing combined.
Definition compare := PromonadConjugateCompositionIso P P H H IdN pure sequencing E D.
Definition coherence := promonad_conjugate_comp P P H H IdN pure sequencing E D.
Definition paste := promonad_conjugate_boundary_paste P P H H IdN pure sequencing E D.
Definition reset : State →r State := MakeFunS_resp
  {|resp_func (_ : State) := ((false,false) : State); resp_proper := λ _ _ _, (eq_refl,eq_refl)|}.
Example twice_reset : twice (tt,tt) reset (false,false) = (false,true) := eq_refl.
Example direct_reset : direct (tt,tt) reset (false,false) = (false,true) := eq_refl.
Definition reversed := PromonadBoundaryComp P H D E.
Example order_matters : direct (tt,tt) reset (false,false) <>
  PromonadConjugateN P P H H IdN pure sequencing reversed (tt,tt) reset (false,false).
Proof. discriminate. Qed.
Example comparison_inverse (s : State) : (compare.2 tt).1 s = s := eq_refl.
End Model.
