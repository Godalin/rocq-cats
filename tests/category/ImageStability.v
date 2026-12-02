From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.ProductPullback
  Cat.Pullback
  Cat.Morphism
  Cat.Subobject
  Cat.Image
  Topos.Core
  Topos.Sub
  Topos.Image
  Topos.ImageStability.

(** The supplied vertex and the ambient inverse-image choice are independent. *)

Section SuppliedSquare.
Context (C : Topos) {X Y Z P : C}
  {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
  (H : is_pullback f k P u v).

Definition stable_image_comparison
  : Sub_fmap k (ToposImage f) ~Sub ToposImage v
  := topos_image_pullback H.

Definition stable_image_factor
  : Hom P (Sub_fmap k (ToposImage f))
  := topos_image_pullback_factor H.

Example stable_factor_selected
  : stable_image_factor
    = (snd stable_image_comparison).1 ∘ topos_image_factor v
  := eq_refl.

Definition stable_candidate_image
  : is_image v (sub_mono _ (Sub_fmap k (ToposImage f)))
  := topos_image_pullback_is_image H.

Example stable_factor_comm
  : Sub_fmap k (ToposImage f) ∘ stable_image_factor ≈ v.
Proof. exact (topos_image_pullback_factor_comm H). Qed.

Example stable_factor_boundary
  : pb2 k (ToposImage f) ∘ stable_image_factor ≈ topos_image_factor f ∘ u.
Proof. exact (topos_image_pullback_factor_boundary H). Qed.

Example stable_factor_cancel {D : C}
    (a b : Hom (Sub_fmap k (ToposImage f)) D)
    (E : a ∘ stable_image_factor ≈ b ∘ stable_image_factor)
  : a ≈ b.
Proof. exact (topos_image_pullback_factor_epi H D a b E). Qed.

Example stable_image_rewriting {Q : C} (a b : Hom Q Z) (E : a ≈ b)
  : image_predicate f ∘ (k ∘ a) ≈ image_predicate v ∘ b.
Proof. rewrite <- comp_assoc, (image_predicate_pullback H), E. reflexivity. Qed.

Example supplied_epi_cancel (Ef : is_epi f) {D : C} (a b : Hom Z D)
    (E : a ∘ v ≈ b ∘ v)
  : a ≈ b.
Proof. exact (topos_pullback_epi H Ef D a b E). Qed.

End SuppliedSquare.

(** Actual product pullbacks need no point in the unchanged factor. *)

Example product_projection_epi (C : Topos) (A : C) {X Y : C} (k : Hom Y X)
    (E : is_epi (π1 : Hom (X × A) X))
  : is_epi (π1 : Hom (Y × A) Y).
Proof. exact (topos_pullback_epi (product_projection_pullback k A) E). Qed.

(** The existing chosen epimorphic image factor also remains epi under
    any supplied pullback; no new factorization is selected. *)

Example pullback_of_image_factor (C : Topos) {X Y Z P : C}
    (f : Hom X Y) (k : Hom Z (ToposImage f))
    {u : Hom P X} {v : Hom P Z}
    (H : is_pullback (topos_image_factor f) k P u v)
  : is_epi v.
Proof. exact (topos_pullback_epi H (topos_image_factor_epi f)). Qed.
