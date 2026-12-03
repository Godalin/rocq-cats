From Cats Require Import
  Cat.Core Cat.Morphism Cat.Product.Core Cat.Pullback Cat.Coequalizer
  Cat.Colimit.Coequalizer
  Cat.Subobject Topos.Core Topos.Sub Topos.Image Topos.EffectiveEpi
  Topos.EffectiveEquivalence Topos.Coequalizer.

(** Consumers retain the original relation and the selected image quotient. *)

Section Quotient.
Context (C : Topos) {A : C} (R : Sub (A × A))
  (ER : ∀ Q : C, Equivalence
    (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩)).

Example selected_projection
  : equivalence_quotient R = topos_image_factor (RelationClassMap R) := eq_refl.

Definition original_kernel
  : is_pullback (equivalence_quotient R) (equivalence_quotient R)
      R (π1 ∘ R) (π2 ∘ R)
  := equivalence_relation_kernel R ER.

Example retained_kernel_factor {Q : C} (x y : Hom Q A)
    (F : equivalence_quotient R ∘ x ≈ equivalence_quotient R ∘ y)
  : (snd original_kernel Q x y F).1
    = (snd (equivalence_quotient_relation R ER x y) F).1 := eq_refl.

Definition quotient_universal := equivalence_quotient_universal R ER.

Definition chosen_mediator {Z : C} (h : Hom A Z)
    (L : h ∘ (π1 ∘ R) ≈ h ∘ (π2 ∘ R))
  : Hom (EquivalenceQuotient R) Z := (snd quotient_universal Z h L).1.

Example selected_quotient_mediator {Z : C} (h : Hom A Z)
    (L : h ∘ (π1 ∘ R) ≈ h ∘ (π2 ∘ R))
  : (snd quotient_universal Z h L).1
    = epi_descend original_kernel (equivalence_quotient_epi R) h L := eq_refl.

(** The coequalizer mediator is read in the original category, not the
    opposite category used internally by the candidate interface. *)

Example quotient_rewrite {Z W Q : C} (h : Hom A Z)
    (L : h ∘ (π1 ∘ R) ≈ h ∘ (π2 ∘ R)) (t : Hom Z W)
    (a b : Hom Q A) (F : a ≈ b)
  : (t ∘ (chosen_mediator h L ∘ equivalence_quotient R)) ∘ a
    ≈ (t ∘ h) ∘ b.
Proof.
  assert (D : chosen_mediator h L ∘ equivalence_quotient R ≈ h).
  { exact (this (snd quotient_universal Z h L).2). }
  rewrite D, F. reflexivity.
Qed.

Example class_map_rewrite (S : Sub (A × A)) (F : R ~Sub S)
  : RelationClassMap R ≈ RelationClassMap S.
Proof. rewrite F. reflexivity. Qed.

(** Reuse general coequalizer uniqueness to compare with the already
    selected ambient coequalizer, rather than identifying quotient objects. *)

Definition existing_coequalizer_iso
  : EquivalenceQuotient R ≅[C] ToposCoequalizer (π1 ∘ R) (π2 ∘ R)
  := coequalizer_unique quotient_universal
      (topos_coequalizer_universal (π1 ∘ R) (π2 ∘ R)).

End Quotient.
