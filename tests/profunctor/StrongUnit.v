From Cats Require Import Cat.Profunctor.StrongUnit.
From Cats.Set.Category Require Import
  Core
  Monoid.
From Cats Require Import Data.Bool.Group.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** The lifted comparisons retain the original forward and inverse maps.
    These conversion checks also pin the strength stored in the bundle. *)

Section StoredMaps.
Context {C : Cat} (MC : HasMonoidal C) (P : @StrongProf _ MC).
Context `{HL : !HasProfComp C C C (StrongHomProf MC) P}.
Context `{HR : !HasProfComp C C C P (StrongHomProf MC)}.

Example left_forward_map
  : (StrongProfLeftUnitor MC P).1.1 = ProfLeftUnitorN P
  := eq_refl.
Example left_inverse_map
  : (StrongProfLeftUnitor MC P).2.1.1 = ProfLeftUnitorInvN P
  := eq_refl.
Example right_forward_map
  : (StrongProfRightUnitor MC P).1.1 = ProfRightUnitorN P
  := eq_refl.
Example right_inverse_map
  : (StrongProfRightUnitor MC P).2.1.1 = ProfRightUnitorInvN P
  := eq_refl.
End StoredMaps.

(** Use actual special Hom coends on SetCat. Deliberately supply the
    opposite unit's choice: the comparisons must work for supplied coends,
    rather than depend on their own canonical evaluation representation. *)

Module HomModel.
Definition C := SetCat@{Set Set _ _}.
Definition MC : HasMonoidal C := SetCart_HasMonoidal.
Definition H
  : Fct ((C^op) ×C C) (SetCat@{Set Set _ _})
  := HomProf C.
Definition A : @StrongProf _ MC := MakeStrongProf H (HomProfStrength MC).
Definition HL : HasProfComp C C C H H := ProfRightUnitComp H.
Definition HR : HasProfComp C C C H H := ProfLeftUnitComp H.
Definition L := @StrongProfLeftUnitor C MC A HL.
Definition R := @StrongProfRightUnitor C MC A HR.

Program Definition flip : BoolS →r BoolS := MakeFunS_resp {|resp_func := negb|}.

Definition input : H (BoolS,BoolS) := Lift flip.

Example left_context_roundtrip (z b : bool)
  : lower (L.1.1 (BoolS ⊗ BoolS,BoolS ⊗ BoolS)
      (@prof_strength C MC _
        (StrongProf_hasProfStrength
          (@StrongProfComp C MC (StrongHomProf MC) A HL))
        BoolS BoolS BoolS (L.2.1.1 (BoolS,BoolS) input))) (z,b)
    = (z,negb b).
Proof. destruct z,b; vm_compute; reflexivity. Qed.

Example right_context_roundtrip (z b : bool)
  : lower (R.1.1 (BoolS ⊗ BoolS,BoolS ⊗ BoolS)
      (@prof_strength C MC _
        (StrongProf_hasProfStrength
          (@StrongProfComp C MC A (StrongHomProf MC) HR))
        BoolS BoolS BoolS (R.2.1.1 (BoolS,BoolS) input))) (z,b)
    = (z,negb b).
Proof. destruct z,b; vm_compute; reflexivity. Qed.

(** The inverse laws apply to the full supplied coend, not just generators. *)

Example left_full_inverse
  : @HomEq (@StrongProfCat _ MC) _ _ (L.2.1 ∘ L.1) id
  := fst L.2.2.
Example right_full_inverse
  : @HomEq (@StrongProfCat _ MC) _ _ (R.2.1 ∘ R.1) id
  := fst R.2.2.
End HomModel.
