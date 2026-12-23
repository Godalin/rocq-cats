From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.Arrow
  Algebra.Monoid.Category.
From Cats.Set.Category Require Import
  Core
  Monoid
  Promonad.
From Cats Require Import Data.Bool.Group.

Local Open Scope algebra_scope.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope computation_scope.
Local Open Scope ob_scope.

(** The stored functor and selected operations are independent of a competing
    presentation on the same functor. No law-record equality is requested. *)

Section Choices.
Context {C : Cat} (P : Fct ((C^op) ×C C) SetCat).
Context (first second : HasPromonadOps P).
Definition first_ops : PromonadOps C := MakePromonadOps P first.
Definition second_ops : PromonadOps C := MakePromonadOps P second.
Example stored_functor : PromonadOpsToFct first_ops = P := eq_refl.
Example first_choice
  : PromonadOps_hasPromonadOps first_ops = first
  := eq_refl.
Example second_choice
  : PromonadOps_hasPromonadOps second_ops = second
  := eq_refl.
Fail Check (eq_refl : PromonadOps_hasPromonadOps first_ops = second).
End Choices.

(** Pure lifting's Proper evidence must be derived, not supplied by this
    client. The rewrite occurs inside respectful sequential pairing. *)

Section Rewriting.
Context {C : Cat} (P : Fct ((C^op) ×C C) SetCat) (H : HasPromonadOps P).
Context {X Y Z : C} (f g : Hom X Y) (E : f ≈ g) (y : P (Y,Z)).
Example pure_rewrite
  : pureᵖ[H; f] ⋙ᵖ[H] y ≈S pureᵖ[H; g] ⋙ᵖ[H] y.
Proof. rewrite E. reflexivity. Qed.
End Rewriting.

(** Opposite endomorphism multiplication runs its left factor first.
    The two Boolean state effects below do not commute. The constant
    promonad ignores value-arrow data but retains this actual effect monoid. *)

Module Effects.
Definition C := SetCat@{Set Set _ _}.
Definition MC : HasMonoidal C := SetCart_HasMonoidal.
Definition M := EndMonoid (C^op) BoolS.
Definition O := ConstPromonadOps C M.
Definition H := PromonadOps_hasPromonadOps O.
Definition K := PromonadCompCat O H.
Definition A := ConstPromonadArrow MC M.
Definition context_fct := @ContextF C K MC A BoolS.

Program Definition flip : BoolS →r BoolS := MakeFunS_resp {|resp_func := negb|}.
Program Definition reset : BoolS →r BoolS := MakeFunS_resp
  {|resp_func _ := false|}.

Example selected_pure (f : Hom[C] BoolS BoolS)
  : @fmap C K A BoolS BoolS f = @promonad_pure C O H BoolS BoolS f
  := eq_refl.
Example selected_sequence (f g : M)
  : @comp K BoolS BoolS BoolS g f =
      @promonad_seq_resp C O H BoolS BoolS BoolS (f,g)
  := eq_refl.
Example context_functor_selected (f : M)
  : @fmap (@ComputationCat C K MC A) (@ComputationCat C K MC A)
      context_fct BoolS BoolS f = f
  := eq_refl.
Example selected_context (f : M)
  : @arrow_context C K MC A (Arrow_hasArrow A) BoolS BoolS BoolS f = f
  := eq_refl.

Example sequence_computes (b : bool)
  : (@comp K BoolS BoolS BoolS reset flip) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example swapped_order_differs (b : bool)
  : (@comp K BoolS BoolS BoolS reset flip) b <>
      (@comp K BoolS BoolS BoolS flip reset) b.
Proof. destruct b; vm_compute; discriminate. Qed.
Example pure_computes (b : bool)
  : (@fmap C K A BoolS BoolS flip) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example context_computes (b : bool)
  : (@arrow_context C K MC A
    (Arrow_hasArrow A) BoolS BoolS BoolS flip) b
    = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example contextual_sequence_computes (b : bool)
  : (@arrow_context C K MC A (Arrow_hasArrow A) BoolS BoolS BoolS
      (@comp K BoolS BoolS BoolS reset flip)) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Effects.
