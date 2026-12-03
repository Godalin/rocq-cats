From Cats Require Import
  Cat.Core Cat.Morphism Cat.RegularEpi Cat.RegularImage Cat.RegularImageMap
  Topos.Core Topos.Image Topos.RegularEpi Topos.RegularImageMap.

(** General clients preserve selected mediators and rewrite actual boundaries. *)

Section Generic.
Context {C : Cat} {A B I X Y J : C}
  (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
  (d : Hom X J) (D : is_regular_epi d) (n : J ↣ Y)
  (a : Hom A X) (b : Hom B Y) (H : b ∘ (m ∘ e) ≈ (n ∘ d) ∘ a).

Example original_diagonal
  : regular_image_map e E m d n a b H
      = regular_epi_diagonal e E n (d ∘ a) (b ∘ m)
          (regular_image_map_square e m d n a b H) := eq_refl.

Example source_rewrite {Q : C} (u v : Hom Q A) (F : u ≈ v)
  : (regular_image_map e E m d n a b H ∘ e) ∘ u ≈ (d ∘ a) ∘ v.
Proof. rewrite regular_image_map_source, F. reflexivity. Qed.

Context (a' : Hom X A) (b' : Hom Y B)
  (G : b' ∘ (n ∘ d) ≈ (m ∘ e) ∘ a')
  (L : a' ∘ a ≈ id[A]) (R : a ∘ a' ≈ id[X]).

Example retained_reverse
  : (regular_image_map_iso e E m d D n a b H a' b' G L R).1
      = regular_image_map d D n e m a' b' G := eq_refl.

Example reverse_source
  : (regular_image_map_iso e E m d D n a b H a' b' G L R).1 ∘ d ≈ e ∘ a'.
Proof. apply regular_image_map_source. Qed.
Example reverse_target
  : m ∘ (regular_image_map_iso e E m d D n a b H a' b' G L R).1 ≈ b' ∘ n.
Proof. apply regular_image_map_target. Qed.

End Generic.

(** Topos consumers keep the old factors and compare reverse maps by Hom equality. *)

Section ToposConsumer.
Context (C : Topos) {A B X Y : C} (f : Hom A B) (g : Hom X Y)
  (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a)
  (a' : Hom X A) (b' : Hom Y B) (G : b' ∘ g ≈ f ∘ a')
  (L : a' ∘ a ≈ id[A]) (R : a ∘ a' ≈ id[X]).

Example original_topos_reverse
  : (topos_image_map_iso f g a b H a' b' G L R).1
      ≈ topos_image_map g f a' b' G.
Proof.
  apply (regular_epi_epi (topos_image_factor_regular g)).
  transitivity (topos_image_factor f ∘ a').
  - apply regular_image_map_source.
  - symmetry. apply topos_image_map_source.
Qed.

End ToposConsumer.
