From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.ConjugationFull.
From Cats.Set.Category Require Import
  Core
  Promonad.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import PromonadStrengthReflection PromonadConjugation.
Module Positive.
Module S := PromonadStrengthReflection.Model.
Definition P := S.P.
Definition H := S.HP.
Definition K := S.K.
Definition pure (X Y : S.B.S.C) (f : Hom X Y)
  : @carrier_equiv (P (X,Y)) (@promonad_pure S.B.S.C P H X Y f) (@promonad_pure S.B.S.C P H X Y f) := reflexivity _.
Definition sequencing (X Y Z : S.B.S.C) (x : P (X,Y)) (y : P (Y,Z))
  : @carrier_equiv (P (X,Z)) (@promonad_seq S.B.S.C P H X Y Z x y) (@promonad_seq S.B.S.C P H X Y Z x y) := reflexivity _.
Definition F := PromonadMapF P P H H IdN pure sequencing.
Definition full : is_full F.
Proof. intros X Y y. exists y. reflexivity. Defined.
Program Definition flipN : PromonadPureF P H ⇒ PromonadPureF P H := MakeNat
  {|nt X := true|}
  {|nat_naturality := _|}.
Next Obligation. reflexivity. Qed.
Definition E : PromonadPureF P H ≅N PromonadPureF P H.
Proof. exists flipN. intro X. exists true. split; reflexivity. Defined.
Lemma fixed : PromonadConjugateN P P H H IdN pure sequencing E ≈N IdN.
Proof.
  apply (snd (promonad_conjugate_fixed_iff P P H H IdN pure sequencing E)).
  intros X Y x. destruct x; reflexivity.
Qed.
Definition auto := PromonadFullBoundaryIso P P H H IdN pure sequencing full E fixed.
Definition criterion := promonad_full_boundary_extension_iff P P H H IdN pure sequencing full E.
Example original_forward : auto.1 tt = true := eq_refl.
Example original_inverse : (auto.2 tt).1 = true := eq_refl.
Example nonidentity : auto.1 tt <> @id K tt.
Proof. discriminate. Qed.
End Positive.

(** The xor embedding is faithful but not full. Flip commutes with its
    image, yet reset prevents extension to all Boolean endomorphisms. *)
Module Limited.
Module S := PromonadStrengthReflection.Model.
Module M := PromonadConjugation.Model.
Lemma fixed_image : PromonadConjugateN S.P S.B.Q S.HP S.B.M.H S.a S.pure S.sequencing M.E ≈N S.a.
Proof.
  apply (snd (promonad_conjugate_fixed_iff S.P S.B.Q S.HP S.B.M.H S.a S.pure S.sequencing M.E)).
  intros X Y x b. destruct x,b; reflexivity.
Qed.
Lemma target_not_fixed : (PromonadConjugateN S.B.Q S.B.Q S.B.M.H S.B.M.H IdN M.pure M.sequencing M.E ≈N IdN) → False.
Proof. intro H. specialize (H (tt,tt) S.B.M.E.reset true). discriminate H. Qed.
Definition not_full := S.not_full.
End Limited.
