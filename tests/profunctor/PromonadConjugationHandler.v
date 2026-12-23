From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.ConjugationHandler
  Cat.Profunctor.Promonad.ConjugationFixed.
From Cats.Set.Category Require Import Core.
From CatsTests.profunctor Require Import PromonadConjugationFull PromonadMap.
Module Positive.
Module X := PromonadConjugationFull.Positive.
Module S := X.S.
Definition P := X.P.
Definition H := X.H.
Definition R := S.B.Q.
Definition HR := S.B.M.H.
Definition mapped := PromonadHandlerBoundaryIso P R H HR S.a S.pure S.sequencing X.E.
Definition post := PromonadConjugatePostIso P P R H H HR IdN S.a X.pure X.sequencing S.pure S.sequencing X.E.
Definition reflection := promonad_faithful_conjugate_fixed_iff P P R H H HR IdN S.a
  X.pure X.sequencing S.pure S.sequencing X.E S.faithful.
Definition fixed_image := fst reflection X.fixed.
Definition Hcu := promonad_map_comp_pure P P R H H HR IdN S.a X.pure S.pure.
Definition Hcm := promonad_map_comp_seq P P R H H HR IdN S.a X.sequencing S.sequencing.
Definition direct := PromonadConjugateN P R H HR (S.a ∘Nv IdN) Hcu Hcm mapped.
Example mapped_forward (b : bool) : mapped.1 tt b = negb b := eq_refl.
Example mapped_inverse (b : bool) : (mapped.2 tt).1 b = negb b := eq_refl.
Example image_retained (x b : bool) : direct (tt,tt) x b = S.a (tt,tt) x b.
Proof. destruct x,b; reflexivity. Qed.
Definition not_full := S.not_full.
End Positive.

(** Erasure hides non-fixedness, so faithful reflection cannot be weakened. *)
Module Limited.
Module M := PromonadConjugation.Model.
Module Z := PromonadMap.Model.
Definition b := Z.M.a.1.
Definition Hbu := fst Z.preservation.
Definition Hbm := snd Z.preservation.
Definition mapped := PromonadHandlerBoundaryIso M.P M.P M.H M.H b Hbu Hbm M.E.
Definition Hcu := promonad_map_comp_pure M.P M.P M.P M.H M.H M.H IdN b M.pure Hbu.
Definition Hcm := promonad_map_comp_seq M.P M.P M.P M.H M.H M.H IdN b M.sequencing Hbm.
Lemma image_fixed : PromonadConjugateN M.P M.P M.H M.H (b ∘Nv IdN) Hcu Hcm mapped ≈N (b ∘Nv IdN).
Proof.
  apply (snd (promonad_conjugate_fixed_iff M.P M.P M.H M.H (b ∘Nv IdN) Hcu Hcm mapped)).
  intros X Y f v. reflexivity.
Qed.
Lemma original_not_fixed : (PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing M.E ≈N IdN) → False.
Proof. intro H. specialize (H (tt,tt) M.A.B.M.E.reset true). discriminate H. Qed.
Example image_boundary : mapped.1 tt false = false := eq_refl.
End Limited.
