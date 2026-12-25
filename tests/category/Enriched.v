From Cats Require Import
  Cat.Enriched.Underlying
  Cat.Enriched.Monoid.
From Cats.Set.Category Require Import Enriched.

#[local]
Open Scope monoidal_scope.

(** Keep the object levels distinct from the base hom and
    equality levels and from one another. *)

Section Sizes.
Universes o h p l a b.
Constraint h < p, p < l, l < a, a < b.
Context {V : Cat@{o h p l l}} `{!HasMonoidal V}
  (C : EnrichedCat@{a _ _ _ _ _ _ _ _} V)
  (D : EnrichedCat@{b _ _ _ _ _ _ _ _} V)
  (F : EnrichedFct C D).

Example underlying_sizes
  : Cat@{a h p _ _}
  := UnderlyingCat C.

Example identity_component (X : C)
  : UnderlyingN (IdEnrichedN F) X = enriched_id (F X)
  := eq_refl.

End Sizes.

(** Both operations and the homomorphism compute through the
    one-object construction without comparing law witnesses. *)

Section OneObject.
Context {V : Cat} `{!HasMonoidal V} (A B : MonoidObj V).

Example recovered_unit
  : e[EnrichedEnd (MonoidObjEnrichedCat A) tt] = e[A]
  := eq_refl.

Example recovered_mul
  : m[EnrichedEnd (MonoidObjEnrichedCat A) tt] = m[A]
  := eq_refl.

Example recovered_map (f : MonoidHomS A B)
  : (EnrichedEndMap (MonoidHomEnrichedF f) tt).1 = f.1
  := eq_refl.

End OneObject.

(** The underlying arrows are maps out of the singleton.
    Evaluation recovers the supplied representative. *)

Section Ordinary.
Universes o h p l.
Constraint h < p, p < l, l < o.
Context (C : Cat@{o h p l l}).

Example roundtrip {X Y : C} (f : Hom X Y)
  : fmap (SetEvalF C) (fmap (SetPointF C) f) = f
  := eq_refl.

Example point_comparison
  : SetEvalF C ∘F SetPointF C ≅N @IdF C
  := SetPointEvalIso C.

Example eval_comparison
  : SetPointF C ∘F SetEvalF C
    ≅N @IdF (UnderlyingCat (SetEnrichment C))
  := SetEvalPointIso C.

End Ordinary.
