From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Context.LiftIsomorphism.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.

(* The base relation and the fiber relation both retain Boolean Type tokens. *)
Definition I : UnitFiber →r UnitFiber := id_resp.
Definition inverse_choice (b : bool) : is_iso (C := SetCat) I.
Proof.
  exists (@const_resp UnitFiber UnitFiber b). split.
  - intros x. exact false.
  - intros x. exact true.
Defined.
Definition A : Ty E UnitFiber := @const_resp UnitFiber Codes second_code.
Definition inv0 := context_lift_inv E I (inverse_choice false) A.
Definition inv1 := context_lift_inv E I (inverse_choice true) A.
Example chosen_base0 : (inv0 (true; true)).1 = false.
Proof. reflexivity. Qed.
Example chosen_base1 : (inv1 (true; true)).1 = true.
Proof. reflexivity. Qed.
Example retained_value0 : (inv0 (true; true)).2 = true.
Proof. reflexivity. Qed.
Example retained_value1 : (inv1 (true; false)).2 = false.
Proof. reflexivity. Qed.
Example distinct_native_choices : ~ @eq bool (inv0 (true; true)).1 (inv1 (true; true)).1.
Proof. change (false <> true). discriminate. Qed.
Definition left0 := context_lift_inv_l E I (inverse_choice false) A.
Definition right0 := context_lift_inv_r E I (inverse_choice false) A.
Definition projection0 := context_lift_inv_proj E I (inverse_choice false) A.
Example choices_equivalent : (inv0 : Hom[SetCat] (UnitFiber ▹[E] A) (UnitFiber ▹[E] A[I]Ty[E])) ≈ inv1.
Proof.
  apply (context_lift_inv_unique E I (inverse_choice true) A).
  exact (context_lift_inv_r E I (inverse_choice false) A).
Qed.

(* A second consumer has a nonconstant code and an ordinary Boolean base. *)
Program Definition V : Ty E BoolS := MakeFunS_resp
  {|resp_func x := if x then first_code else second_code|}.
Definition neg_inverse : is_iso (C := SetCat) Neg.
Proof. exists Neg. split; intros x; destruct x; exact eq_refl. Defined.
Definition varying_inverse := context_lift_inv E Neg neg_inverse V.
Example varying_forward_base : (Neg^+[E, V] (true; true)).1 = false.
Proof. reflexivity. Qed.
Example varying_forward_value : (Neg^+[E, V] (true; true)).2 = true.
Proof. reflexivity. Qed.
Example varying_inverse_base : (varying_inverse (true; false)).1 = false.
Proof. reflexivity. Qed.
Definition varying_left := context_lift_inv_l E Neg neg_inverse V.
Definition varying_right := context_lift_inv_r E Neg neg_inverse V.
Definition varying_pair := @context_lift_inv_pair SetCat E EC BoolS BoolS Neg neg_inverse V.
