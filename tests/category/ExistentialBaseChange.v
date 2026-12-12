From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Product.Core
  Topos.Core
  Topos.Sub
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.Exists
  Topos.ExistsProjection.

(** An actual predicate-functor square over a packed topos. All choices
    come from that same bundle, including the derived equalizers. *)

Section BaseChangeClient.
Context (C : Topos) (A : C) {X Y : C} (k : Hom X Y).

Definition existential_square
  : PredicateReindexF k ∘F PredicateExistsF (π1 : Hom (Y × A) Y)
    ≅N PredicateExistsF (π1 : Hom (X × A) X) ∘F PredicateReindexF (k × id[A])
  := PredicateExistsProjectionBCIso A k.

Example forward_square_data (f : Hom (Y × A) Ω)
  : existential_square.1 f
    = fst (Cats.Topos.PredicateOrder.classified_sub_congr
        (exists_projection_comp f k))
  := eq_refl.

Example inverse_square_data (f : Hom (Y × A) Ω)
  : InvN existential_square.1 existential_square.2 f
    = snd (Cats.Topos.PredicateOrder.classified_sub_congr
        (exists_projection_comp f k))
  := eq_refl.

(** The square acts naturally on actual entailment factors, rather than
    merely identifying predicate objects. *)

Example square_naturality (f g : Hom (Y × A) Ω) (H : f ⊢Ω g)
  : existential_square.1 g
      ∘ fmap (PredicateReindexF k ∘F PredicateExistsF (π1 : Hom (Y × A) Y)) H
    ≈ fmap (PredicateExistsF (π1 : Hom (X × A) X)
        ∘F PredicateReindexF (k × id[A])) H ∘ existential_square.1 f.
Proof. exact (nat_naturality existential_square.1 H). Qed.

Example substitution_stability (f : Hom (Y × A) Ω)
  : (∃Ω[(π1 : Hom (Y × A) Y)] f) ∘ k
    ≈ ∃Ω[(π1 : Hom (X × A) X)] (f ∘ (k × id[A])).
Proof. apply exists_projection_comp. Qed.

Example composite_square {Z : C} (l : Hom Y Z)
  : PredicateExistsProjectionPasteN A k l
    ≈N (PredicateExistsProjectionBCIso A (l ∘ k)).1.
Proof. apply predicate_exists_projection_pasting. Qed.

Example identity_square
  : PredicateExistsProjectionUnitN A X
    ≈N IdN.
Proof. apply predicate_exists_projection_unit. Qed.

(** Setoid rewriting through the stable existential uses its derived Proper. *)

Lemma stable_existential_rewriting (f g : Hom (Y × A) Ω) (H : f ≈ g)
  : (∃Ω[(π1 : Hom (Y × A) Y)] f) ∘ k
    ≈ ∃Ω[(π1 : Hom (X × A) X)] (g ∘ (k × id[A])).
Proof. rewrite H. apply exists_projection_comp. Qed.

End BaseChangeClient.
