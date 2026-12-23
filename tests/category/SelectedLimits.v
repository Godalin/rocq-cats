From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Pullback
  Cat.Equalizer
  Cat.Coequalizer
  Cat.Coproduct.Core
  Cat.Pushout.
From Cats.Set.Category Require Import
  Core
  Equalizer
  Coequalizer.

(** * Registered fixed-category choices

    These test-only bundles exercise the chosen structures as Minks components.
    Their inherited views must keep the supplied witnesses by conversion. *)

Minks.Struct PullbackChoice
  over category : Cat
  with selectedPullback : HasPullback.

Minks.Struct InitialPullbackChoice
  extends PullbackChoice
  with selectedInitial : HasInitial.

Section Choices.
Context (C : Cat) (P Q : HasPullback C) (I J : HasInitial C).

Example inherited_pullback_choice
  : PullbackChoice_selectedPullback
      (InitialPullbackChoiceToPullbackChoice
        (InitialPullbackChoiceOfPullbackChoice (MakePullbackChoice C P) I))
      = P
  := eq_refl.

Example first_initial_choice
  : InitialPullbackChoice_selectedInitial
      (InitialPullbackChoiceOfPullbackChoice (MakePullbackChoice C P) I) = I
  := eq_refl.

Example second_pullback_choice
  : PullbackChoice_selectedPullback (MakePullbackChoice C Q) = Q
  := eq_refl.

Example second_initial_choice
  : InitialPullbackChoice_selectedInitial
      (InitialPullbackChoiceOfPullbackChoice (MakePullbackChoice C Q) J) = J
  := eq_refl.

Example initial_is_same_dual_choice
  : @init C I = @term (C^op) (@hasOpTerminal C I)
  := eq_refl.

(** Rewriting a pullback mediator inside composition uses the category's
    actual Proper instance, after deriving its equality by universality. *)

Lemma mediator_rewriting {X Y Z A B : C}
    (f : Hom X Z) (g : Hom Y Z)
    (a a' : Hom A X) (b b' : Hom A Y)
    (H : f ∘ a ≈ g ∘ b) (H' : f ∘ a' ≈ g ∘ b')
    (Ha : a ≈ a') (Hb : b ≈ b')
    (k : Hom (@Pb C P X Y Z f g) B)
  : k ∘ @pb C P X Y Z f g A a b H
      ≈ k ∘ @pb C P X Y Z f g A a' b' H'.
Proof.
  rewrite (@pb_proper C P X Y Z f g A a b H a' b' H' Ha Hb).
  reflexivity.
Qed.

End Choices.

(** Pack two independent choices on the same category. Coequalizing uses
    precisely the opposite equalizer carried by the second component. *)

Minks.Struct EqualizerChoices
  over category : Cat
  with  selectedEqualizer : HasEqualizer,
        selectedCoequalizer : HasCoequalizer.

Example packed_op_equalizer (C : Cat) (E : HasEqualizer C) (Q : HasCoequalizer C)
  : @hasOpEqualizer _ (EqualizerChoices_selectedCoequalizer (MakeEqualizerChoices C E Q))
    = @hasOpEqualizer C Q
  := eq_refl.

(** On setoids, both mediators recover the supplied map on representatives. *)

Section SetoidMediators.
#[local] Existing Instance SetCat_HasEqualizer.
#[local] Existing Instance SetCat_HasCoequalizer.

Context {X Y Q : SetC} (f g : X →r Y).

Example equalizer_mediator_value (q : Q →r X)
    (H : (f ∘r q) ≈f (g ∘r q)) (x : Q)
  : eqι (C := SetCat) f g (equalize (C := SetCat) q H x) = q x
  := eq_refl.

Example coequalizer_mediator_value (q : Y →r Q)
    (H : (q ∘r f) ≈f (q ∘r g)) (y : Y)
  : coequalize (C := SetCat) q H (coeqπ (C := SetCat) f g y) = q y
  := eq_refl.

End SetoidMediators.

(** Both dual choices can be packed on one category. Rewriting a leg uses
    the copairing Proper instance for the selected opposite product. *)

Minks.Struct CoproductPushoutChoices
  over category : Cat
  with  selectedCoproduct : HasCoproduct,
        selectedPushout : HasPushout.

Example packed_copair_rewriting (C : CoproductPushoutChoices) {X Y Z : C}
    (f f' : Hom X Z) (g : Hom Y Z) (H : f ≈ f')
  : ⦗f,g⦘ ≈ ⦗f',g⦘.
Proof. rewrite H. reflexivity. Qed.
