From Cats Require Import
  Cat.Core Cat.Terminal Cat.Morphism Cat.Subobject Cat.Pullback
  Topos.Core Topos.Sub Topos.Image Topos.ImageStability Topos.EpiDescent.

(** An arbitrary epimorphic-monic factorization compares to the actual
    chosen image, with both source and target boundaries. *)

Section ChosenImage.
Context (C : Topos) {A B I : C} (e : Hom A I) (E : is_epi e) (m : I ↣ B).
Let f := m ∘ e.
Let H : ToposImage f ∘ topos_image_factor f ≈ m ∘ e
  := topos_image_factor_comm f.

Definition chosen_image_compare
  := epi_mono_compare e E m (topos_image_factor f) (sub_mono _ (ToposImage f)) H.

Example chosen_image_compare_source
  : chosen_image_compare ∘ e ≈ topos_image_factor f.
Proof. apply epi_mono_compare_source. Qed.

Example chosen_image_compare_target
  : ToposImage f ∘ chosen_image_compare ≈ m.
Proof. apply epi_mono_compare_target. Qed.

Definition chosen_image_compare_iso : is_iso chosen_image_compare
  := epi_mono_compare_iso e E m (topos_image_factor f)
      (topos_image_factor_epi f) (sub_mono _ (ToposImage f)) H.

Example chosen_image_compare_rewrite {Q : C} (x y : Hom Q I) (F : x ≈ y)
  : ToposImage f ∘ (chosen_image_compare ∘ x) ≈ m ∘ y.
Proof. rewrite <- comp_assoc, chosen_image_compare_target, F. reflexivity. Qed.
End ChosenImage.

(** Descent also applies to the actual epi selected by any supplied
    pullback square, rather than assuming a fresh epimorphism. *)

Section BaseChangedDescent.
Context (C : Topos) {A B Z P X Y : C}
  {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
  (H : is_pullback e k P u v) (E : is_epi e)
  (m : X ↣ Y) (a : Hom P X) (b : Hom Z Y)
  (K : m ∘ a ≈ b ∘ v).

Definition base_changed_descent := epi_descent v (topos_pullback_epi H E) m a b K.

Example base_changed_descent_top : base_changed_descent ∘ v ≈ a.
Proof. apply epi_descent_top. Qed.

Example base_changed_descent_bottom : m ∘ base_changed_descent ≈ b.
Proof. apply epi_descent_bottom. Qed.

Example base_changed_descent_unique (d : Hom Z X) (Hd : m ∘ d ≈ b)
  : d ≈ base_changed_descent.
Proof. apply epi_descent_unique. exact Hd. Qed.
End BaseChangedDescent.
