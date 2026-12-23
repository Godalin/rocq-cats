From Cats Require Import
  Cat.Profunctor.StrongAssociator
  Cat.Profunctor.StrongUnit.
From Cats.Set.Category Require Import
  Core
  Monoid.
From Cats Require Import Data.Bool.Group.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** The lifted comparison keeps both original mediators by conversion. *)

Section OriginalMaps.
Context {C : Cat} (MC : HasMonoidal C) (R Q P : @StrongProf _ MC).
Context `{HPQ : !HasProfComp C C C Q P}.
Context `{HQR : !HasProfComp C C C R Q}.
Context `{HL : !HasProfComp C C C R (Q ∘Pr P)}.
Context `{HR : !HasProfComp C C C (R ∘Pr Q) P}.

Example forward_map
  : (StrongProfAssociator MC R Q P).1.1 = ProfAssociatorN R Q P
  := eq_refl.
Example inverse_map
  : (StrongProfAssociator MC R Q P).2.1.1 = ProfAssociatorInvN R Q P
  := eq_refl.
End OriginalMaps.

(** Actual special Hom coends use different left and right choices for
    the inner pairs. Negation followed by a constant distinguishes order. *)

Module HomModel.
Definition C := SetCat@{Set Set _ _}.
Definition MC : HasMonoidal C := SetCart_HasMonoidal.
Definition H
  : Fct ((C^op) ×C C) (SetCat@{Set Set _ _})
  := HomProf C.
Definition A : @StrongProf _ MC := StrongHomProf MC.
Definition HPQ : HasProfComp C C C H H := ProfLeftUnitComp H.
Definition HQR : HasProfComp C C C H H := ProfRightUnitComp H.
Definition QP := @ProfComp C C C H H HPQ.
Definition RQ := @ProfComp C C C H H HQR.
Definition HL : HasProfComp C C C H QP := ProfLeftUnitComp QP.
Definition HR : HasProfComp C C C RQ H := ProfRightUnitComp RQ.
Definition L := @StrongProfComp C MC A (@StrongProfComp C MC A A HPQ) HL.
Definition R := @StrongProfComp C MC (@StrongProfComp C MC A A HQR) A HR.
Definition I := @StrongProfAssociator C MC A A A HPQ HQR HL HR.

Program Definition flip : BoolS →r BoolS := MakeFunS_resp {|resp_func := negb|}.
Program Definition zero : BoolS →r BoolS := MakeFunS_resp
  {|resp_func _ := false|}.

Definition input : L (BoolS,BoolS)
  := @coend_cowedge C SetCat (ProfCompKernel H QP BoolS BoolS)
      (@hasProfCompCoend C C C H QP HL BoolS BoolS) BoolS
      (@coend_cowedge C SetCat (ProfCompKernel H H BoolS BoolS)
        (@hasProfCompCoend C C C H H HPQ BoolS BoolS) BoolS
        (Lift flip,Lift zero),Lift (id_resp (X := BoolS))).

Example context_order (z b : bool)
  : lower (I.1.1 (BoolS ⊗ BoolS,BoolS ⊗ BoolS)
      ((prof_strength (S := StrongProf_hasProfStrength L) BoolS) input))
    (z,b)
      = (z,false).
Proof. destruct z,b; vm_compute; reflexivity. Qed.

Example inverse_context_order (z b : bool)
  : lower (I.2.1.1 (BoolS ⊗ BoolS,BoolS ⊗ BoolS)
      ((prof_strength (S := StrongProf_hasProfStrength R) BoolS)
        (I.1.1 (BoolS,BoolS) input))) (z,b) = (z,false).
Proof. destruct z,b; vm_compute; reflexivity. Qed.

Example swapped_order_differs (b : bool)
  : lower (I.1.1 (BoolS,BoolS) input) b <> flip (zero b).
Proof. destruct b; vm_compute; discriminate. Qed.

Example full_left_inverse
  : @HomEq (@StrongProfCat _ MC) _ _ (I.2.1 ∘ I.1) id
  := fst I.2.2.
Example full_right_inverse
  : @HomEq (@StrongProfCat _ MC) _ _ (I.1 ∘ I.2.1) id
  := snd I.2.2.
End HomModel.
