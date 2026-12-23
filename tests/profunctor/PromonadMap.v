From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.Map
  Cat.Profunctor.Promonad.Morphism.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadMorphism.
Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** Use the accepted nonidentity effect erasure diagram to obtain the
    computational functor, retaining that same map on every Hom. *)
Module Model.
Module M := PromonadMorphism.Model.
Module B := M.B.
Definition preservation := fst (strong_promonad_hom_iff B.S.MC B.S.HC B.Q B.Q
  B.M.H B.M.H B.M.HS B.M.HS M.a) M.erase_diagrams.
Definition F := PromonadMapF B.Q B.Q B.M.H B.M.H M.a.1 (fst preservation) (snd preservation).
Definition K := PromonadCompCat B.Q B.M.H.
Definition pure_iso := PromonadMapPureIso B.Q B.Q B.M.H B.M.H M.a.1 (fst preservation) (snd preservation).
Definition context_law := @promonad_map_context B.S.C B.S.MC B.Q B.Q B.M.H B.M.H M.a.1
  (fst preservation) (snd preservation)
    (StrongProf_hasProfStrength B.Q) (StrongProf_hasProfStrength B.Q)
  B.M.HS B.M.HS M.a.2.
Example same_arrow (f : B.Q (tt,tt))
  : @fmap K K F tt tt f = M.a.1 (tt,tt) f := eq_refl.
Example image_nonidentity
  : (@fmap K K F tt tt B.M.E.reset) true <> B.M.E.reset true.
Proof. vm_compute; discriminate. Qed.
Example sequence_computes
  : (@fmap K K F tt tt (@comp K tt tt tt B.M.E.reset B.M.E.flip)) true = true.
Proof. vm_compute; reflexivity. Qed.
Example pure_comparison_computes (b : bool) : (pure_iso.1 tt) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example pure_inverse_computes (b : bool) : ((pure_iso.2 tt).1) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Model.
