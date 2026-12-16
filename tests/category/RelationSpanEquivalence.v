From Cats Require Import Cat.Core Cat.RelationSpan Cat.RelationSpanPreservation Cat.RelationSpanEquivalence.

(** Extraction retains the actual supplied operation result. *)

Section Operations.
Context {C : Cat} {R A : C} (r s : Hom R A)
  (Ref : ∀ Q : C, Reflexive (@relation_span C R A r s Q))
  (Sym : ∀ Q : C, Symmetric (@relation_span C R A r s Q)).
Example original_reflexivity
  : RelationSpanReflexivityMap r s Ref = (Ref A id[A]).1 := eq_refl.
Example original_reversal
  : RelationSpanSymmetryMap r s Sym
      = (Sym R r s (relation_span_generic r s)).1 := eq_refl.
End Operations.
