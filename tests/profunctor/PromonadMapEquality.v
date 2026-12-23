From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.MapEquality
  Cat.Profunctor.Promonad.MapComposition.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import PromonadInverse.
Local Open Scope ob_scope.

(** Double conjugation and identity have the same specified effect map.
    Their computation functors are compared without identifying functions
    or law records. The effects still sequence noncommutatively. *)
Module Model.
Module A := PromonadInverse.Model.
Definition K := A.K.
Definition double := A.I.1 ∘Nv A.I.1.
Definition pure := promonad_map_comp_pure A.B.Q A.B.Q A.B.Q A.B.M.H A.B.M.H A.B.M.H
  A.I.1 A.I.1 A.pure A.pure.
Definition sequencing := promonad_map_comp_seq A.B.Q A.B.Q A.B.Q A.B.M.H A.B.M.H A.B.M.H
  A.I.1 A.I.1 A.sequencing A.sequencing.
Definition id_pure (X Y : A.B.S.C) (f : Hom X Y)
  := reflexivity (R := carrier_equiv (A.B.Q (X,Y))) (promonad_pure A.B.M.H f).
Definition id_seq (X Y Z : A.B.S.C) (x : A.B.Q (X,Y)) (y : A.B.Q (Y,Z))
  := reflexivity (R := carrier_equiv (A.B.Q (X,Z))) (promonad_seq A.B.M.H x y).
Lemma double_eq : double ≈N IdN.
Proof. intros XY f. exact (A.involutive XY f). Qed.
Definition F := PromonadMapF A.B.Q A.B.Q A.B.M.H A.B.M.H double pure sequencing.
Definition G := PromonadMapF A.B.Q A.B.Q A.B.M.H A.B.M.H IdN id_pure id_seq.
Definition compare := PromonadMapEqIso A.B.Q A.B.Q A.B.M.H A.B.M.H double IdN
  pure sequencing id_pure id_seq double_eq.
Definition pure_coherence := @promonad_map_eq_pure_coherence A.B.S.C A.B.Q A.B.Q
  A.B.M.H A.B.M.H double IdN pure sequencing id_pure id_seq double_eq.
Example same_arrow (f : A.B.Q (tt,tt))
  : @fmap K K F tt tt f = double (tt,tt) f := eq_refl.
Example reset_computes (b : bool) : (@fmap K K F tt tt A.B.M.E.reset) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example sequence_computes (b : bool)
  : (@fmap K K F tt tt (@comp K tt tt tt A.B.M.E.reset A.B.M.E.flip)) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example reverse_sequence_computes (b : bool)
  : (@fmap K K F tt tt (@comp K tt tt tt A.B.M.E.flip A.B.M.E.reset)) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example inverse_component (b : bool) : (compare.2 tt).1 b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma actual_rewrite (f : A.B.Q (tt,tt))
  : @HomEq K tt tt (@comp K tt tt tt (@fmap K K F tt tt f) (@id K tt))
      (@fmap K K G tt tt f).
Proof.
  change (@HomEq K tt tt (@comp K tt tt tt (double (tt,tt) f) (@id K tt)) f).
  rewrite (double_eq (tt,tt) f). apply (@comp_id_r K).
Qed.
End Model.
