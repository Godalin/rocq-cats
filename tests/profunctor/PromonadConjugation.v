From Stdlib Require Import Bool.
From Cats Require Import Cat.Core Cat.Profunctor.Promonad.Conjugation.
From CatsTests.profunctor Require Import PromonadInverse.
Local Open Scope ob_scope.
Module Model.
Module A := PromonadInverse.Model.
Definition P := A.B.Q.
Definition H := A.B.M.H.
Definition K := A.K.
Program Definition flipN : PromonadPureF P H ⇒ PromonadPureF P H
  := MakeNat {|nt X := A.B.M.E.flip|} {|nat_naturality := _|}.
Next Obligation. intro b. reflexivity. Qed.
Definition E : PromonadPureF P H ≅N PromonadPureF P H.
Proof.
  exists flipN. intro X. exists A.B.M.E.flip.
  split; intro b; apply Bool.negb_involutive.
Defined.
Definition pure (X Y : A.B.S.C) (f : Hom X Y)
  := reflexivity (R := carrier_equiv (P (X,Y))) (promonad_pure H f).
Definition sequencing (X Y Z : A.B.S.C) (x : P (X,Y)) (y : P (Y,Z))
  := reflexivity (R := carrier_equiv (P (X,Z))) (promonad_seq H x y).
Definition N := PromonadConjugateN P P H H IdN pure sequencing E.
Definition F := PromonadConjugateF P P H H IdN pure sequencing E.
Definition compare := PromonadConjugateIso P P H H IdN pure sequencing E.
Example original_conjugation (f : P (tt,tt)) (b : bool)
  : N (tt,tt) f b = A.conjugateN (tt,tt) f b := eq_refl.
Example reset_computes (b : bool) : (@fmap K K F tt tt A.B.M.E.reset) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example comparison_computes (b : bool) : compare.1 tt b = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example inverse_computes (b : bool) : (compare.2 tt).1 b = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example nonidentity_component : compare.1 tt false <> (@id K tt) false.
Proof. vm_compute; discriminate. Qed.
Definition pure_law := promonad_conjugate_pure P P H H IdN pure sequencing E.
Definition sequence_law := promonad_conjugate_seq P P H H IdN pure sequencing E.
End Model.
