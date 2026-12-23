From Cats Require Import
  Cat.Computational.Arrow.Pure
  Cat.Computational.Arrow.Static
  Cat.Computational.Freyd
  Data.Bool.Group.
From Cats.Set.Category Require Import
  CCC
  Product.
From Cats.Set.Computational Require Import
  Reader
  State.

Local Open Scope computation_scope.
Local Open Scope monoidal_scope.

(** The pure inclusion preserves the selected context and structural
    maps. No interchange assumption is needed. *)

Section ClassicalView.
Context {C K : Cat} `{HC : !HasCart C} (A : FreydCat C K).
Let D := FreydPremonoidal A.
Let J : Fct C D := ArrowPureF A.

Example left_pure {X Y : C} (Z : C) (f : Hom X Y)
  : tensor_l (C := D) Z (fmap J f) ≈ fmap J (id[Z] × f).
Proof. exact (arrow_second_arr A f Z). Qed.

Example right_pure {X Y : C} (Z : C) (f : Hom X Y)
  : tensor_r (C := D) Z (fmap J f) ≈ fmap J (f × id[Z]).
Proof. exact (arrow_first_arr A f Z). Qed.

Example central_pure {X Y : C} (f : Hom X Y)
  : is_central (C := D) (fmap J f).
Proof. exact (arrow_pure_central A f). Qed.

Example pure_left_unitor (X : C)
  : @HomEq D _ _ (tensor_unitor_l (C := D) X).1
      (fmap J (tensor_unitor_l (C := C) X).1).
Proof. reflexivity. Qed.

Example pure_right_unitor (X : C)
  : @HomEq D _ _ (tensor_unitor_r (C := D) X).1
      (fmap J (tensor_unitor_r (C := C) X).1).
Proof. reflexivity. Qed.

Example pure_associator (X Y Z : C)
  : @HomEq D _ _ (tensor_assoc (C := D) X Y Z).1
      (fmap J (tensor_assoc (C := C) X Y Z).1).
Proof. reflexivity. Qed.

Example pure_symmetry (X Y : C)
  : @HomEq D _ _ (tensor_sym (C := D) X Y)
      (fmap J (⟨π2, π1⟩ : Hom (X × Y) (Y × X))).
Proof. reflexivity. Qed.

(** The packed functor factors the same pure inclusion. All comparison
    maps and their inverses compute in the center. *)

Let L := FreydCenterSymMonoidalF A.

Example pure_factorization
  : CenterF D ∘F L ≅N J := FreydCenterIso A.

Example pure_map {X Y : C} (f : Hom X Y)
  : fmap (CenterF D) (fmap L f) = fmap J f := eq_refl.

Example pure_unit : φ₀[L] = id := eq_refl.
Example pure_tensor (X Y : C) : φ₂[L; X; Y] = id := eq_refl.

Example pure_unit_inverse
  : (MonoidalUnitIso L).2.1 = id := eq_refl.

Example pure_tensor_inverse (X Y : C)
  : ((MonoidalTensorIso L).2 (X, Y)).1 = id := eq_refl.

Example pure_exchange_square (X Y : C)
  : fmap L σₚ[X; Y] ∘ φ₂[L; X; Y]
    ≈ φ₂[L; Y; X] ∘ σₚ[L X; L Y]
  := fct_tensor_sym L X Y.

End ClassicalView.

(** Packaging must not identify the object, arrow or equality
    universes of values and computations. *)

Section FreydLevels.
Universes p u o q v k.
Constraint p < u, u < o, o < q, q < v, v < k.
Context {C : Cat@{o u p _ _}} {K : Cat@{k v q _ _}}
  `{HC : !HasCart C} (A : FreydCat C K).

Definition independent_levels
  : SymMonoidalFct C (CenterCat (FreydPremonoidal A))
  := FreydCenterSymMonoidalF A.

End FreydLevels.

(** Compare the pure, static Reader and state interpretations. *)

Local Existing Instance SetCat_HasCC.

Definition PureFreyd : FreydCat SetCat SetCat := PureArrow.
Definition ReaderFreyd
  : FreydCat SetCat (StaticCat (ReaderA BoolS))
  := StaticArrow (ReaderA BoolS).
Definition StateFreyd : FreydCat SetCat _ := StateArrow BoolS.

Local Definition PureView := FreydPremonoidal PureFreyd.
Local Definition ReaderView := FreydPremonoidal ReaderFreyd.
Local Definition StateView := FreydPremonoidal StateFreyd.

Example pure_exchange
  : tensor_sym (C := PureView) BoolS BoolS (true, false) = (false, true)
  := eq_refl.

Example reader_exchange (environment : bool)
  : tensor_sym (C := ReaderView) BoolS BoolS tt environment (true, false)
    = (false, true)
  := eq_refl.

Example state_left_context (f : BoolS →r StateF BoolS BoolS)
    (z x s : bool)
  : tensor_l (C := StateView) (X := BoolS) (Y := BoolS) BoolS f (z, x) s
    = ((z, fst (f x s)), snd (f x s))
  := eq_refl.

Example state_right_context (f : BoolS →r StateF BoolS BoolS)
    (z x s : bool)
  : tensor_r (C := StateView) (X := BoolS) (Y := BoolS) BoolS f (x, z) s
    = ((fst (f x s), z), snd (f x s))
  := eq_refl.

(** Each write returns its input. Only the final state distinguishes
    the two orders of the same pair of computations. *)

Definition put_state (s : BoolS) : BoolS →r StateF BoolS BoolS.
Proof.
  refine (MakeFunS_resp
    {|resp_func := λ x : BoolS, (_ : BoolS →r (BoolS ×S BoolS))|}).
  exact (MakeFunS_resp {|resp_func _ := (x, s)|}).
Defined.

Example state_left_then_right
  : @tensor_sequence StateView _ BoolS BoolS BoolS BoolS
      (put_state true) (put_state false) (false, true) false
    = ((false, true), false)
  := eq_refl.

Example state_right_then_left
  : (tensor_r (C := StateView) (X := BoolS) (Y := BoolS) BoolS
       (put_state true)
      ∘ tensor_l (C := StateView) (X := BoolS) (Y := BoolS) BoolS
          (put_state false))
      (false, true) false
    = ((false, true), true)
  := eq_refl.
