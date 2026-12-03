From Cats Require Import
  Cat.Core Cat.Morphism Cat.Coequalizer Cat.RegularEpi
  Cat.Pullback Topos.Core Topos.Image Topos.EffectiveEpi Topos.RegularEpi.

(** Generic consumers need no chosen limits or classifier. *)

Section Generic.
Context {C : Cat} {A B X Y : C} (e : Hom A B)
  (E E' : is_regular_epi e) (m : X ↣ Y)
  (a : Hom A X) (b : Hom B Y) (H : m ∘ a ≈ b ∘ e).

Example diagonal_rewrite {Q : C} (u v : Hom Q A) (F : u ≈ v)
  : (regular_epi_diagonal e E m a b H ∘ e) ∘ u ≈ a ∘ v.
Proof. rewrite regular_epi_diagonal_top, F. reflexivity. Qed.

Example independent_pair_diagonal
  : regular_epi_diagonal e E m a b H ≈ regular_epi_diagonal e E' m a b H.
Proof. apply regular_epi_diagonal_congr. reflexivity. Qed.

End Generic.

(** The Topos witness stores the supplied pair and the existing descent. *)

Section ToposConsumer.
Context (C : Topos) {A B K Z : C} {e : Hom A B} {u v : Hom K A}
  (H : is_pullback e e K u v) (E : is_epi e)
  (h : Hom A Z) (L : h ∘ u ≈ h ∘ v).

Definition regular := topos_epi_regular H E.

Example supplied_vertex : regular.1 = K := eq_refl.
Example supplied_first_leg : regular.2.1 = u := eq_refl.
Example supplied_second_leg : regular.2.2.1 = v := eq_refl.
Example original_descent
  : (snd regular.2.2.2 Z h L).1 = epi_descend H E h L := eq_refl.

Definition actual_image_regular := topos_image_factor_regular e.

(** Pullback regularity keeps a separately supplied kernel, not the ambient one. *)

Context {P W J : C} {k : Hom W B} {p : Hom P A} {q : Hom P W}
  (F : is_pullback e k P p q) {r s : Hom J P}
  (G : is_pullback q q J r s).

Definition pulled_regular := topos_pullback_regular_epi F regular G.
Example pulled_kernel_vertex : pulled_regular.1 = J := eq_refl.
Example pulled_kernel_leg : pulled_regular.2.1 = r := eq_refl.

End ToposConsumer.
