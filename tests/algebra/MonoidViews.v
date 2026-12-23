From Cats Require Import
  Algebra.Monoid.Conjugation
  Algebra.Monoid.Presentation
  Cat.Monoidal.Monoid
  Data.Bool.Group.
From Cats.Set.Category Require Import
  Core
  Monoid.
From Cats.Set Require Import
  Constant.
From CatsTests.algebra Require Import
  MonoidExtensions.

Local Open Scope algebra_scope.

(** The object type need not live in Set. The internal and external
    comparisons work in either strict carrier/equality order. *)

Section Levels.
Universes u p l o.
Constraint u < p, p < l, Set < o, o < l.

Definition high_equality
  : MonoidObjCat (SetCat@{u p _ l}) ≃C OneObjCat@{_ _ _ _ _ o l u p}
  := monoid_obj_one_obj_equiv.

Definition high_carrier
  : MonoidObjCat (SetCat@{p u _ l}) ≃C OneObjCat@{_ _ _ _ _ o l p u}
  := monoid_obj_one_obj_equiv.

End Levels.

(** Two specified-equal units with different native values keep their
    own representatives through both comparisons. *)

Definition recovered (M : Monoid) : Monoid
  := OneObjMonoid (monoid_obj_one_obj_equiv.1 (SetMonoidObj M)).

Example selected_units
  : ((1 : recovered FirstMonoid), (1 : recovered SecondMonoid))
    = (false, true).
Proof. reflexivity. Qed.

Example selected_units_equivalent
  : (1 : recovered FirstMonoid) ≈S (1 : recovered SecondMonoid).
Proof. exact true. Qed.

(** The endomorphism monoid of a two-element set detects reversal
    of composition and nontrivial conjugation. *)

Program Definition flip : BoolS →r BoolS
  := MakeFunS_resp {|resp_func := negb|}.

Definition zero : BoolS →r BoolS := const[BoolS] (false : BoolS).

Definition flip_iso : BoolS ≅[SetCat] BoolS.
Proof. exists flip, flip. split; intros []; reflexivity. Defined.

Definition E := EndMonoid SetCat BoolS.
Definition conjugate := EndMonoidConjF flip_iso.

Program Definition conjugate_iso : @IdF B(E) ≅N conjugate
  := (MakeNat {|nt _ := flip|} {|nat_naturality := _|}; _).
Next Obligation. intros []; reflexivity. Qed.
Next Obligation.
  intro X. exists flip. split; intros []; reflexivity.
Defined.

Example distinct_actions
    (H : one_fct_eq (C := MonoidOneObj E) (D := MonoidOneObj E)
      IdF conjugate)
  : False.
Proof. pose proof (H zero false) as K. discriminate K. Qed.

(** The composite equivalence keeps the order of both products and
    computes on the nonidentity functor in both directions. *)

Definition internal_E := SetMonoidObj E.
Definition presented_E := monoid_obj_one_obj_equiv.1 internal_E.

Example flip_after_zero
  : (@comp presented_E tt tt tt flip zero) false = true.
Proof. reflexivity. Qed.

Example zero_after_flip
  : (@comp presented_E tt tt tt zero flip) false = false.
Proof. reflexivity. Qed.

Definition recovered_E := monoid_obj_one_obj_equiv.2.1 (MonoidOneObj E).

Definition internal_conjugate
  := @fmap _ _ monoid_obj_one_obj_equiv.2.1
       (MonoidOneObj E) (MonoidOneObj E) conjugate.

Example conjugate_underlying : internal_conjugate.1 zero true = true.
Proof. reflexivity. Qed.

Example conjugate_roundtrip
  : @fmap _ _ (@fmap _ _ monoid_obj_one_obj_equiv.1
        recovered_E recovered_E internal_conjugate) tt tt zero false
    = true.
Proof. reflexivity. Qed.
