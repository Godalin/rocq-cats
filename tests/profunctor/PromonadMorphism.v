From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.Morphism.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadMonoid.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** Erasing every effect to the unit is a nonidentity endomorphism of the
    actual noncommuting effect model. Both diagrams keep this same map. *)
Module Model.
Module B := PromonadMonoid.Model.
Program Definition eraseN : B.Q ⇒ B.Q
  := MakeNat
    {|nt XY := MakeFunS_resp {|resp_func _ := @id_resp BoolS|}|}
    {|nat_naturality := _|}.
Next Obligation. intros f g E b. reflexivity. Qed.
Next Obligation. intros x b. reflexivity. Qed.
Lemma erase_strength
  : is_prof_strength_hom
    (SP := StrongProf_hasProfStrength B.Q)
    (SQ := StrongProf_hasProfStrength B.Q) eraseN.
Proof. intros Z X Y f b. reflexivity. Qed.
Definition a : StrongProfHomS (MC := B.S.MC) B.Q B.Q := (eraseN; erase_strength).
Example same_map : a.1 = eraseN := eq_refl.
Example same_witness : a.2 = erase_strength := eq_refl.

Lemma erase_diagrams
  : @is_monoid_hom (StrongProfCat B.S.C (MC := B.S.MC)) (StrongProfMonoidal B.S.MC B.S.HC)
      B.O B.O a.
Proof.
  apply (snd (strong_promonad_hom_iff B.S.MC B.S.HC B.Q B.Q
    B.M.H B.M.H B.M.HS B.M.HS a)).
  split; intros; intro b; reflexivity.
Qed.
Example nonidentity : a.1 (tt,tt) B.M.E.reset true <> B.M.E.reset true.
Proof. vm_compute; discriminate. Qed.
Definition pair := @prof_comp_inject B.S.C B.S.C B.S.C B.Q B.Q tt tt
  (@hasProfCompCoend B.S.C B.S.C B.S.C B.Q B.Q (B.S.HC B.Q B.Q) tt tt) tt
  (B.M.E.flip,B.M.E.reset).
Definition mapped := @ProfCompMapN B.S.C B.S.C B.S.C B.Q B.Q B.Q B.Q
  (B.S.HC B.Q B.Q) (B.S.HC B.Q B.Q) a.1 a.1.
Example diagram_left : a.1 (tt,tt) ((m[B.O]).1 (tt,tt) pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example diagram_right : (m[B.O]).1 (tt,tt) (mapped (tt,tt) pair) true = true.
Proof. vm_compute; reflexivity. Qed.
End Model.
