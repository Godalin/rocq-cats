From Cats Require Import
  Cat.Core Cat.Morphism Cat.RegularEpi Cat.RegularFactorization
  Topos.Core Topos.Image Topos.RegularEpi Topos.RegularFactorization.

(** Stored candidate images and maps keep the actual factors. *)

Section ChosenConsumers.
Context {C : Cat} `{RF : !HasRegularFactorization C}
  {A B X Y : C} (f : Hom A B) (g : Hom X Y)
  (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a).

Example candidate_factor : (fst (regular_factor_is_image f)).1 = regular_factor f := eq_refl.
Example map_rewrite {Q : C} (u v : Hom Q A) (F : u ≈ v)
  : (regular_factor_map f g a b H ∘ regular_factor f) ∘ u
      ≈ (regular_factor g ∘ a) ∘ v.
Proof. rewrite regular_factor_map_source, F. reflexivity. Qed.

End ChosenConsumers.

(** The explicit Topos conversion stores every original component. *)

Section OriginalTopos.
Context (C : Topos) {A B : C} (f : Hom A B).
Fail Definition no_default : HasRegularFactorization C := ltac:(typeclasses eauto).
Let RF := @ToposRegularFactorization C _ _ _ _ _.

Example original_object : @RegularFactorObj C RF _ _ f = (ToposImage f : C) := eq_refl.
Example original_factor : @regular_factor C RF _ _ f = topos_image_factor f := eq_refl.
Example original_mono : @regular_mono C RF _ _ f = sub_mono _ (ToposImage f) := eq_refl.
Example original_equation : @regular_factor_comm C RF _ _ f = topos_image_factor_comm f := eq_refl.
Example original_regularity
  : @regular_factor_regular C RF _ _ f = topos_image_factor_regular f := eq_refl.

End OriginalTopos.
