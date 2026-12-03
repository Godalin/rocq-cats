From Cats Require Import
  Cat.Core Cat.Morphism Cat.Image Cat.RegularEpi Cat.RegularImage
  Topos.Core Topos.Image Topos.RegularEpi Topos.RegularImage.

(** Image minimality retains the original source factor. *)

Section Generic.
Context {C : Cat} {A B I J : C} (f : Hom A B)
  (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B) (H : m ∘ e ≈ f)
  (d : Hom A J) (D : is_regular_epi d) (n : J ↣ B)
  (K : n ∘ d ≈ m ∘ e).

Example original_factor : (fst (regular_factor_image f e E m H)).1 = e := eq_refl.
Example reverse_diagonal
  : (regular_image_compare_iso e E m d D n K).1
      = regular_epi_diagonal d D m e n (symmetry K) := eq_refl.

Example comparison_rewrite {Q : C} (a b : Hom Q A) (F : a ≈ b)
  : (regular_image_compare e E m d n K ∘ e) ∘ a ≈ d ∘ b.
Proof. rewrite regular_image_compare_source, F. reflexivity. Qed.

Example reverse_source
  : (regular_image_compare_iso e E m d D n K).1 ∘ d ≈ e.
Proof. apply regular_epi_diagonal_top. Qed.
Example reverse_target
  : m ∘ (regular_image_compare_iso e E m d D n K).1 ≈ n.
Proof. apply regular_epi_diagonal_bottom. Qed.

End Generic.

(** The Topos specialization computes to the same general comparison. *)

Section ToposConsumer.
Context (C : Topos) {A B I : C} (f : Hom A B)
  (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B) (H : m ∘ e ≈ f).

Example original_image_diagonal
  : topos_regular_image_compare f e E m H
      = regular_epi_diagonal e E (sub_mono _ (ToposImage f))
          (topos_image_factor f) m (topos_regular_image_square f e m H)
  := eq_refl.

End ToposConsumer.
