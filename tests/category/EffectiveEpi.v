From Cats Require Import
  Cat.Core Cat.Morphism Cat.Pullback Cat.Coequalizer
  Topos.Core Topos.Image Topos.ImageStability Topos.EffectiveEpi.

(** The coequalizer retains the original epi and its codomain. *)

Section SuppliedKernel.
Context (C : Topos) {A B K Z : C} {e : Hom A B} {u v : Hom K A}
  (H : is_pullback e e K u v) (E : is_epi e)
  (h : Hom A Z) (L : h ∘ u ≈ h ∘ v).

Definition descended := epi_descend H E h L.
Definition kernel_coequalizer := epi_kernel_pair_coequalizer H E.

Example retained_mediator
  : (snd kernel_coequalizer Z h L).1 = descended := eq_refl.

Example descended_beta : descended ∘ e ≈ h.
Proof. exact (epi_descend_beta H E h L). Qed.

Example descended_unique (d : Hom B Z) (D : d ∘ e ≈ h)
  : d ≈ descended.
Proof. exact (epi_descend_unique H E h L d D). Qed.

Example descended_rewrite {Q : C} (a b : Hom Q A) (F : a ≈ b)
  : (descended ∘ e) ∘ a ≈ h ∘ b.
Proof.
  assert (D : descended ∘ e ≈ h) by exact (epi_descend_beta H E h L).
  rewrite D, F. reflexivity.
Qed.

Example independent_kernel {K' : C} {u' v' : Hom K' A}
    (H' : is_pullback e e K' u' v') (L' : h ∘ u' ≈ h ∘ v')
  : descended ≈ epi_descend H' E h L'.
Proof. exact (epi_descend_choice H E H' h L L'). Qed.

Example descended_congr (h' : Hom A Z) (L' : h' ∘ u ≈ h' ∘ v)
    (F : h ≈ h') : descended ≈ epi_descend H E h' L'.
Proof. exact (epi_descend_congr H E h h' L L' F). Qed.

Example descended_natural {W : C} (h' : Hom A W)
    (L' : h' ∘ u ≈ h' ∘ v) (t : Hom Z W) (F : h' ≈ t ∘ h)
  : epi_descend H E h' L' ≈ t ∘ descended.
Proof. exact (epi_descend_naturality H E h L h' L' t F). Qed.

End SuppliedKernel.

(** The existing selected image factor is a coequalizer of any supplied
    kernel pair, without selecting a different image or quotient. *)

Definition image_factor_coequalizer (C : Topos) {A B K : C}
    (f : Hom A B) {u v : Hom K A}
    (H : is_pullback (topos_image_factor f) (topos_image_factor f) K u v)
  : is_coequalizer u v (ToposImage f) (topos_image_factor f)
  := epi_kernel_pair_coequalizer H (topos_image_factor_epi f).

(** Likewise for the actual projection in any supplied pullback of an epi. *)

Definition base_changed_coequalizer (C : Topos) {A B Z P K : C}
    {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
    (H : is_pullback e k P u v) (E : is_epi e)
    {s t : Hom K P} (J : is_pullback v v K s t)
  : is_coequalizer s t Z v
  := epi_kernel_pair_coequalizer J (topos_pullback_epi H E).
