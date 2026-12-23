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
  DTT.Context.Conversion
  DTT.Unit
  DTT.UnitElimination.
From CatsTests.dtt Require Import UnitModel.

Local Existing Instance U0.
Local Existing Instance HC.
Definition A := UnitTy T BoolS.
Definition HU := chosen_unit_type T BoolS.
Definition s := (unit_type_proj_iso T HU).1.

(* The motive decodes to an ordinary two-element set, not a unit fiber. *)
Definition B : Ty T (BoolS ▹[T] A) := @const_resp (BoolS ▹[T] A) BoolS true.
Program Definition base_case : Tm T BoolS B[s]Ty[T]
  := MakeSectionS_resp (λ x, x) {|section_proper := _|}.
Next Obligation. exact p. Qed.
Program Definition direct_term : Tm T (BoolS ▹[T] A) B
  := MakeSectionS_resp (λ x, x.1) {|section_proper := _|}.
Next Obligation. exact p.1. Qed.
Program Definition constant_case (b : bool) : Tm T BoolS B[s]Ty[T]
  := MakeSectionS_resp (λ _, b) {|section_proper := _|}.
Next Obligation. reflexivity. Qed.

Definition eliminated := unit_elim_resp T HU B base_case.
Example elimination_true : eliminated (true; false) = true.
Proof. reflexivity. Qed.
Example elimination_false : eliminated (false; true) = false.
Proof. reflexivity. Qed.
Example β_native : eliminated (s true) = true.
Proof. reflexivity. Qed.
Example η_native
  : unit_elim_resp T HU B direct_term[s]Tm[T] (true; false) = true.
Proof. reflexivity. Qed.

Example β_law : eliminated[s]Tm[T] ≈S base_case.
Proof. apply unit_elim_β. Qed.
Example η_law : unit_elim_resp T HU B direct_term[s]Tm[T] ≈S direct_term.
Proof. apply unit_elim_η. Qed.
Example unique_extension : direct_term ≈S eliminated.
Proof. apply unit_elim_unique. intros x. reflexivity. Qed.
Example actual_rewrite (b c : Tm T BoolS B[s]Ty[T]) (H : b ≈S c)
  : unit_elim_resp T HU B b ≈S unit_elim_resp T HU B c.
Proof. rewrite H. reflexivity. Qed.

Example distinct_base_cases
  : unit_elim_resp T HU B (constant_case false) (true; false)
      <> unit_elim_resp T HU B (constant_case true) (true; false).
Proof. discriminate. Qed.
Example keeps_elimination
  : (unit_elim_iso T HU B).1 = unit_elim_resp T HU B.
Proof. reflexivity. Qed.
Example iso_inverse_native
  : (unit_elim_iso T HU B).2.1 eliminated false = false.
Proof. reflexivity. Qed.

Definition lift_unit
  := Neg^+[T, A] ∘r (symmetry (unit_ty_sub T Neg))^Ext[T].
Definition lift_comm
  : (context_proj T A ∘r lift_unit) ≈f (Neg ∘r context_proj T A).
Proof. intros x. reflexivity. Qed.
Definition motive_boundary
  : B[lift_unit]Ty[T][s]Ty[T] ≈S B[s]Ty[T][Neg]Ty[T]
  := λ _, eq_refl.
Definition canonical_boundary
  := unit_elim_motive_square T HU HU Neg lift_unit lift_comm B.

Example substitution_law
  : eliminated[lift_unit]Tm[T] ≈S
      unit_elim_resp T HU B[lift_unit]Ty[T]
        (symmetry motive_boundary ▸[T] base_case[Neg]Tm[T]).
Proof. apply (unit_elim_square T HU HU Neg lift_unit lift_comm). Qed.
Example substitution_canonical_boundary
  : eliminated[lift_unit]Tm[T] ≈S
      unit_elim_resp T HU B[lift_unit]Ty[T]
        (symmetry canonical_boundary ▸[T] base_case[Neg]Tm[T]).
Proof. apply (unit_elim_square T HU HU Neg lift_unit lift_comm). Qed.

Example substitution_left_native
  : eliminated[lift_unit]Tm[T] (true; false) = false.
Proof. reflexivity. Qed.

Example substitution_right_native
  : unit_elim_resp T HU B[lift_unit]Ty[T]
      (symmetry motive_boundary ▸[T] base_case[Neg]Tm[T]) (false; true) = true.
Proof. reflexivity. Qed.
Example canonical_right_native
  : unit_elim_resp T HU B[lift_unit]Ty[T]
      (symmetry canonical_boundary ▸[T] base_case[Neg]Tm[T]) (true; true) = false.
Proof. reflexivity. Qed.

(* This motive changes decoded equality with the actual base coordinate. *)
Definition varying_motive : Ty T (BoolS ▹[T] A) := context_proj T A.
Program Definition varying_case : Tm T BoolS varying_motive[s]Ty[T]
  := MakeSectionS_resp
    (λ x, match x as b return Decode b with
      | true => true
      | false => false
      end)
    {|section_proper := _|}.
Next Obligation. destruct p. destruct x; reflexivity. Qed.

Definition varying_eliminated := unit_elim_resp T HU varying_motive varying_case.
Example varying_true : @carrier_equiv (Decode true)
    (varying_eliminated (true; false)) true.
Proof. exact (unit_elim_β T HU varying_motive varying_case true). Qed.
Example varying_false : @carrier_equiv (Decode false)
    (varying_eliminated (false; false)) false.
Proof. exact (unit_elim_β T HU varying_motive varying_case false). Qed.
Example varying_β : varying_eliminated[s]Tm[T] ≈S varying_case.
Proof. apply unit_elim_β. Qed.
