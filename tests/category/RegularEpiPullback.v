From Cats Require Import
  Cat.Core Cat.Morphism Cat.Pullback Cat.Image Cat.RegularEpi Cat.RegularImage
  Cat.RegularEpiPullback Topos.Core Topos.ImageStability Topos.EffectiveEpi
  Topos.RegularEpiPullback.

(** General consumers require only the stability component and given arrows. *)

Section GivenPullback.
Context {C : Cat} `{RS : !IsRegularEpiPullbackStable C}
  {A B Z P Y : C} {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
  (H : is_pullback e k P u v) (E : is_regular_epi e)
  (m : Z ↣ Y) (f : Hom P Y) (F : m ∘ v ≈ f).

Example original_image_leg : (fst (regular_pullback_image H E m f F)).1 = v := eq_refl.

Context {J : C} (d : Hom P J) (D : is_regular_epi d) (n : J ↣ Y)
  (G : n ∘ d ≈ f).

Example comparison_source {Q : C} (a b : Hom Q P) (L : a ≈ b)
  : (regular_pullback_compare H E m f F d n G ∘ v) ∘ a ≈ d ∘ b.
Proof. unfold regular_pullback_compare. rewrite regular_image_compare_source, L. reflexivity. Qed.

Example inverse_source
  : (regular_pullback_compare_iso H E m f F d D n G).1 ∘ d ≈ v.
Proof. apply regular_epi_diagonal_top. Qed.

End GivenPullback.

(** Only the actual leg's kernel is selected; no default is enabled. *)

Section OriginalTopos.
Context (C : Topos) {A B Z P : C}
  {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
  (H : is_pullback e k P u v) (E : is_regular_epi e).

Fail Definition no_default : IsRegularEpiPullbackStable C := ltac:(typeclasses eauto).
Let RS := @ToposRegularEpiPullbackStable C _ _ _ _ _.
Let selected := @regular_epi_pullback_stable C RS _ _ _ _ _ _ _ _ H E.

Example selected_kernel : selected.1 = (P ×[v,v] P : C) := eq_refl.
Example selected_first : selected.2.1 = pb1 v v := eq_refl.
Example selected_second : selected.2.2.1 = pb2 v v := eq_refl.
Example original_coequalizer
  : selected.2.2.2 = epi_kernel_pair_coequalizer
      (pullback_universal (f := v) (g := v))
      (topos_pullback_epi H (regular_epi_epi E)) := eq_refl.

End OriginalTopos.
