From Cats Require Import
  Cat.Core Cat.Morphism Cat.Pullback Cat.Coequalizer Cat.RegularEpi
  Cat.RegularEpiKernelPair Cat.Regular Topos.Core Topos.EffectiveEpi
  Topos.RegularEpiKernelPair.

(** The original coequalizer mediator survives the kernel-pair transport. *)

Section OriginalPair.
Context {C : Cat} {A B X K Z : C} {e : Hom A B} {r s : Hom X A}
  (F : is_coequalizer r s B e) {u v : Hom K A}
  (H : is_pullback e e K u v) (h : Hom A Z) (L : h ∘ u ≈ h ∘ v).
Let E : is_regular_epi e := (X; (r; (s; F))).

Example original_mediator
  : regular_epi_kernel_descend E H h L
      = (snd F Z h (kernel_pair_coequalizing H h L r s (fst F))).1 := eq_refl.
Example kernel_mediator
  : (snd (regular_epi_kernel_coequalizer E H) Z h L).1
      = regular_epi_kernel_descend E H h L := eq_refl.

Example beta_rewrite {Q : C} (a b : Hom Q A) (G : a ≈ b)
  : (regular_epi_kernel_descend E H h L ∘ e) ∘ a ≈ h ∘ b.
Proof. rewrite regular_epi_kernel_descend_beta, G. reflexivity. Qed.
End OriginalPair.

(** A regular category's stored factor uses any supplied kernel cone. *)

Section RegularConsumer.
Context (R : RegularCat) {A B K : R} (f : Hom A B)
  {u v : Hom K A}
  (H : is_pullback (regular_factor f) (regular_factor f) K u v).
Definition stored_factor_kernel : is_coequalizer u v (RegularFactorObj f) (regular_factor f)
  := regular_epi_kernel_coequalizer (regular_factor_regular f) H.
End RegularConsumer.

(** The classifier-selected Topos map stays a separate choice. *)

Section ToposConsumer.
Context (C : Topos) {A B K Z : C} {e : Hom A B} (E : is_regular_epi e)
  {u v : Hom K A} (H : is_pullback e e K u v)
  (h : Hom A Z) (L : h ∘ u ≈ h ∘ v).
Example top_comparison_rewrite {Q : C} (a b : Hom Q B) (G : a ≈ b)
  : regular_epi_kernel_descend E H h L ∘ a
      ≈ epi_descend H (regular_epi_epi E) h L ∘ b.
Proof. rewrite (regular_kernel_descend_topos E H h L), G. reflexivity. Qed.
End ToposConsumer.
