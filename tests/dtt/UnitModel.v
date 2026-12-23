From Stdlib Require Import Bool Logic.Eqdep_dec.

(* Nonconstant decoding exercises actual equality transport in unit contexts. *)
From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat
  Section.
From Cats.Set.Category Require Import
  CwF
  UnitTypes.
From Cats Require Import
  DTT.CwF
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Unit.

Program Definition BoolS : SetC
  := MakeSetC bool {|set_equiv := eq|}.
Program Definition UnitFiber : SetC
  := MakeSetC bool {|set_equiv _ _ := bool|}.
Next Obligation. split; red; intros; exact true. Defined.

Definition Fiber (b : bool) : SetC := if b then BoolS else UnitFiber.
Program Definition Decode : FamS BoolS
  := MakeFamS Fiber
    {|transpS x y p :=
        match p in (_ = z) return (Fiber x →r Fiber z) with
        | eq_refl => id_resp
        end|}.
Next Obligation.
  assert (H : p = eq_refl) by (apply UIP_dec; exact bool_dec).
  rewrite H. reflexivity.
Qed.
Next Obligation.
  destruct p, q.
  assert (H : r = eq_refl) by (apply UIP_dec; exact bool_dec).
  rewrite H. reflexivity.
Qed.

Definition unique0 : @is_unique_element UnitFiber _ _ false.
Proof. split; [exact I |]. intros x _. exact true. Qed.
Definition unique1 : @is_unique_element UnitFiber _ _ true.
Proof. split; [exact I |]. intros x _. exact false. Qed.

Definition T := CodeTyTmF Decode.
Definition U0 := CodeUnitTypes Decode false false unique0.
Definition U1 := CodeUnitTypes Decode false true unique1.
Definition HC := CodeExtensions Decode.
Local Existing Instance U0.
Local Existing Instance HC.

Example selected_code : UnitTy T BoolS true = false.
Proof. reflexivity. Qed.
Example selected_intro0 : unit_intro T BoolS true = false.
Proof. reflexivity. Qed.
Example selected_intro1 : @unit_intro SetCat T U1 BoolS true = true.
Proof. reflexivity. Qed.
Example candidate_intro0 : (chosen_unit_type T BoolS BoolS id).1 true = false.
Proof. reflexivity. Qed.
Example selected_section0 : (unit_context_section T BoolS true).2 = false.
Proof. reflexivity. Qed.
Example selected_section1
  : (@unit_context_section SetCat T U1 HC BoolS true).2 = true.
Proof. reflexivity. Qed.
Example same_inverse
  : (unit_context_iso T BoolS).1 = unit_context_section T BoolS.
Proof. reflexivity. Qed.
Example chosen_terms_differ
  : @unit_intro SetCat T U0 BoolS true <> @unit_intro SetCat T U1 BoolS true.
Proof. discriminate. Qed.
Example chosen_terms_equivalent
  : @unit_intro SetCat T U0 BoolS ≈S @unit_intro SetCat T U1 BoolS.
Proof. intros x. exact true. Qed.

Program Definition Neg : BoolS →r BoolS
  := MakeFunS_resp
    {|resp_func := negb; resp_proper := λ x y H, f_equal negb H|}.
Example substitution_intro
  : unit_ty_sub T Neg ▸[T] (unit_intro T BoolS)[Neg]Tm[T] ≈S unit_intro T BoolS.
Proof. apply unit_intro_sub. Qed.
Example substitution_intro_native
  : (unit_ty_sub T Neg ▸[T] (unit_intro T BoolS)[Neg]Tm[T]) true = false.
Proof. reflexivity. Qed.

Example section_naturality
  : Neg^+[T, UnitTy T BoolS] ∘ (symmetry (unit_ty_sub T Neg))^Ext[T]
      ∘ unit_context_section T BoolS ≈ unit_context_section T BoolS ∘ Neg.
Proof. apply unit_context_section_sub. Qed.

Example section_sub_base_native
  : ((Neg^+[T, UnitTy T BoolS] ∘r (symmetry (unit_ty_sub T Neg))^Ext[T]
      ∘r unit_context_section T BoolS) true).1 = false.
Proof. reflexivity. Qed.
Example section_sub_term_native
  : ((Neg^+[T, UnitTy T BoolS] ∘r (symmetry (unit_ty_sub T Neg))^Ext[T]
      ∘r unit_context_section T BoolS) true).2 = false.
Proof. reflexivity. Qed.

Example selected_inverse_left
  : (unit_context_iso T BoolS).1 ∘ context_proj T (UnitTy T BoolS) ≈ id.
Proof. exact (fst (unit_context_iso T BoolS).2). Qed.
Example selected_inverse_right
  : context_proj T (UnitTy T BoolS) ∘ (unit_context_iso T BoolS).1 ≈ id.
Proof. exact (snd (unit_context_iso T BoolS).2). Qed.

(* The nonunit decoded fiber cannot be used by supplying a unit witness. *)
Example nonunit_code (v : Decode true) (Hv : is_unique_element v) : False.
Proof.
  destruct v.
  - discriminate (that Hv false I).
  - discriminate (that Hv true I).
Qed.

Fail Definition wrong_unit_code := CodeUnitTypes Decode true false unique0.

Example unit_pair_rewrite (t u : Tm T BoolS (UnitTy T BoolS)) (H : t ≈S u)
  : context_pair T (UnitTy T BoolS) id (symmetry (unit_ty_sub T id) ▸[T] t)
      ≈ context_pair T (UnitTy T BoolS) id (symmetry (unit_ty_sub T id) ▸[T] u).
Proof. rewrite H. reflexivity. Qed.
