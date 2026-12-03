From Cats Require Import
  Cat.Core Cat.RelationSpan Cat.RelationSpanMap Cat.RelationSpanPreservation.

(** Generic evaluation retains the exact caller-selected factor. *)

Section GenericFactor.
Context {C : Cat} {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (a : Hom A B)
  (V : ∀ Q (x y : Hom Q A),
    relation_span r s x y → relation_span u v (a ∘ x) (a ∘ y)).
Example extracted_factor
  : RelationSpanPreservationMap r s u v a V
      = (V R r s (relation_span_generic r s)).1 := eq_refl.
End GenericFactor.

(** Extraction from an explicit map stores its composite with identity,
    not an artificially normalized arrow. *)

Section MapFactor.
Context {C : Cat} {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (a : Hom A B) (j : Hom R S)
  (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s).
Example extracted_composite
  : RelationSpanPreservationMap r s u v a
      (λ Q x y M, relation_span_map r s u v a j F G M) = j ∘ id[R] := eq_refl.
End MapFactor.
