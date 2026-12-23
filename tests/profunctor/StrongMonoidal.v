From Cats Require Import Cat.Profunctor.StrongMonoidal.
From Cats.Set.Category Require Import
  Core
  Product.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import StrongCoherence.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** Reuse the actual generated-coend model; the new choice is local to
    this consumer and must keep its original strong objects and coends. *)

Module Model.
Module M := SmallModel.
Definition K := @StrongProfCat _ M.MC.
Definition SM : HasMonoidal K := StrongProfMonoidal M.MC M.HC.
#[local] Existing Instance SM.
Definition A := M.A.
Definition AA := @StrongProfComp M.C M.MC A A (M.HC A A).
Definition I := StrongHomProf M.MC.

Example selected_tensor
  : @tensor K _ A A = AA
  := eq_refl.
Example selected_unit
  : @tensor_unit K _ _ = I
  := eq_refl.
Example selected_left_map
  : (@tensor_unitor_l K _ _ A).1.1 =
      (@StrongProfLeftUnitor M.C M.MC A (M.HC I A)).1.1
  := eq_refl.
Example selected_right_map
  : (@tensor_unitor_r K _ _ A).1.1 =
      (@StrongProfRightUnitor M.C M.MC A (M.HC A I)).1.1
  := eq_refl.
Example selected_associator
  : (@tensor_assoc K _ _ A A A).1.1 =
      (@StrongProfAssociator M.C M.MC A A A
        (M.HC A A) (M.HC A A) (M.HC A AA) (M.HC AA A)).2.1.1
  := eq_refl.
Example selected_associator_inverse
  : (@tensor_assoc K _ _ A A A).2.1.1 =
      (@StrongProfAssociator M.C M.MC A A A
        (M.HC A A) (M.HC A A) (M.HC A AA) (M.HC AA A)).1.1
  := eq_refl.

Program Definition flip : BoolS →r BoolS := MakeFunS_resp {|resp_func := negb|}.
Program Definition flipN : A ⇒ A := MakeNat
  {|nt _ := flip|}
  {|nat_naturality := _|}.
Next Obligation. intros x. reflexivity. Qed.
Definition flipA : StrongProfHomS (MC := M.MC) A A
  := (flipN; λ _ _ _ _, eq_refl).

Definition input (x y : bool) : AA (tt,tt)
  := @coend_cowedge M.C SetCat (ProfCompKernel A A tt tt)
      (@hasProfCompCoend M.C M.C M.C A A (M.HC A A) tt tt) tt (x,y).
Program Definition pair_leg (Y : M.C)
  : (A (tt,Y) ×S A (Y,tt)) →r (BoolS ×S BoolS)
  := MakeFunS_resp {|resp_func xy := xy|}.
Next Obligation. intros [x y] [x' y'] E. exact E. Qed.
Definition pair_cowedge
  : Cowedge (ProfCompKernel A A tt tt) (BoolS ×S BoolS)
  := ProfCompCowedge A A pair_leg (λ _ _ _ _ _, (eq_refl,eq_refl)).
Definition observe : AA (tt,tt) →r (BoolS ×S BoolS)
  := @prof_comp_desc M.C M.C M.C A A tt tt
      (@hasProfCompCoend M.C M.C M.C A A (M.HC A A) tt tt)
      (BoolS ×S BoolS) pair_cowedge.

(** The left tensor factor acts on the second execution value. *)

Example tensor_computes (x y : bool)
  : observe ((@tensor_map K _ _ A A A A flipA (strong_prof_id A)).1
      (tt,tt) (input x y)) = (x,negb y).
Proof. destruct x,y; vm_compute; reflexivity. Qed.

Definition unit_input (x : bool)
  : (@StrongProfComp M.C M.MC I A (M.HC I A)) (tt,tt)
  := @coend_cowedge M.C SetCat (ProfCompKernel I A tt tt)
      (@hasProfCompCoend M.C M.C M.C I A (M.HC I A) tt tt) tt
      (x,Lift tt).
Example left_unit_computes (x : bool)
  : (@tensor_unitor_l K _ _ A).1.1 (tt,tt) (unit_input x) = x.
Proof. destruct x; vm_compute; reflexivity. Qed.

Definition right_unit_input (x : bool)
  : (@StrongProfComp M.C M.MC A I (M.HC A I)) (tt,tt)
  := @coend_cowedge M.C SetCat (ProfCompKernel A I tt tt)
      (@hasProfCompCoend M.C M.C M.C A I (M.HC A I) tt tt) tt
      (Lift tt,x).
Example right_unit_computes (x : bool)
  : (@tensor_unitor_r K _ _ A).1.1 (tt,tt) (right_unit_input x) = x.
Proof. destruct x; vm_compute; reflexivity. Qed.

(** Compare maps in the specified equality and exercise actual rewriting. *)

Example tensor_matches_composition (f g : StrongProfHomS (MC := M.MC) A A)
  : @HomEq K _ _ (@tensor_map K _ _ A A A A f g)
      (@StrongProfCompMap M.C M.MC A A A A (M.HC A A) (M.HC A A) f g).
Proof. exact (strong_prof_monoidal_map M.MC M.HC f g). Qed.
Example tensor_rewrite (f g : StrongProfHomS (MC := M.MC) A A) (E : f ≈S g)
  : @HomEq K _ _ (@tensor_map K _ _ A A A A f f)
      (@tensor_map K _ _ A A A A g g).
Proof.
  transitivity
    (@StrongProfCompMap M.C M.MC A A A A (M.HC A A) (M.HC A A) f f).
  - exact (strong_prof_monoidal_map M.MC M.HC f f).
  - rewrite E. symmetry. exact (strong_prof_monoidal_map M.MC M.HC g g).
Qed.
Definition pentagon := strong_prof_monoidal_pentagon M.MC M.HC.
Definition triangle := strong_prof_monoidal_triangle M.MC M.HC A A.
Definition tensor_comparison := StrongProfTensorIso M.MC M.HC.
Example comparison_inverse
  : (tensor_comparison.2 (A,A)).1.1 = IdN (F := AA)
  := eq_refl.
End Model.
