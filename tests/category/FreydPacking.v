From Cats Require Import
  Cat.Computational.Arrow.Pure
  Cat.Computational.Arrow.Static
  Cat.Computational.Freyd
  Instance.Bool.Group
  Instance.Set.CCC
  Instance.Set.Product
  Instance.Set.Reader
  Instance.Set.State.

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
End ClassicalView.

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
  refine {|func := λ x : BoolS, (_ : BoolS →r (BoolS ×S BoolS))|}.
  exact {|func _ := (x, s)|}.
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
