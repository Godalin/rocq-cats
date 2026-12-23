From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.MapComposition.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadInverse
  PromonadMap.
Local Open Scope ob_scope.

(** Compose the nonidentity conjugation and erasure maps of the actual
    noncommuting effect model, keeping both maps and comparison inverses. *)
Module Model.
Module A := PromonadInverse.Model.
Module B := PromonadMap.Model.
Definition F := PromonadMapComposeF B.B.Q B.B.Q B.B.Q B.B.M.H B.B.M.H B.B.M.H
  A.I.1 B.M.a.1 A.pure A.sequencing (fst B.preservation) (snd B.preservation).
Definition compare := PromonadMapComposeIso B.B.Q B.B.Q B.B.Q B.B.M.H B.B.M.H B.B.M.H
  A.I.1 B.M.a.1 A.pure A.sequencing (fst B.preservation) (snd B.preservation).
Definition pure_coherence := promonad_map_comp_pure_coherence B.B.Q B.B.Q B.B.Q
  B.B.M.H B.B.M.H B.B.M.H A.I.1 B.M.a.1 A.pure A.sequencing
  (fst B.preservation) (snd B.preservation).
Definition identity := PromonadMapIdentityIso B.B.Q B.B.M.H.
Definition K := B.K.
Example same_composite (f : B.B.Q (tt,tt))
  : @fmap K K F tt tt f = @fmap K K B.F tt tt (@fmap K K A.F tt tt f) := eq_refl.
Example nonidentity : (@fmap K K F tt tt B.B.M.E.reset) true <> B.B.M.E.reset true.
Proof. vm_compute; discriminate. Qed.
Example sequence_computes (b : bool)
  : (@fmap K K F tt tt (@comp K tt tt tt B.B.M.E.reset B.B.M.E.flip)) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example comparison_inverse (b : bool) : ((compare.2 tt).1) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example identity_component (b : bool) : identity.1 tt b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Definition square := prof_strength_hom_comp
  (SP := StrongProf_hasProfStrength B.B.Q)
  (SQ := StrongProf_hasProfStrength B.B.Q)
  (SR := StrongProf_hasProfStrength B.B.Q)
  B.M.a.1 A.I.1 B.M.erase_strength A.strength.
End Model.
