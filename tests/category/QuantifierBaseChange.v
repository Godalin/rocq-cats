From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Product.Core
  Cat.ProductPullback
  Cat.Pullback
  Cat.Morphism
  Topos.Core
  Topos.Sub
  Topos.Representation
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.ForallAlong
  Topos.Exists
  Topos.ExistsProjection
  Topos.BeckChevalley.

(** A supplied pullback need not be the pullback stored by the packed topos. *)

Section SuppliedSquare.
Context (C : Topos) {X Y Z P : C}
  {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
  (H : is_pullback f k P u v).

(** The graph lift lands in the supplied vertex, independently of the
    ambient pullback object and its chosen universal witness. *)

Definition supplied_graph_lift
  : Hom (ClassifiedSub
      (@graph_predicate C _ _ _ (@Cats.Cat.Limit.Finite.ProductPullbackEqualizer C _ _)
        X Y f ∘ (k × id[X]))) P
  := pullback_graph_lift H.

Example supplied_lift_choice (K : is_pullback f k P u v)
  : supplied_graph_lift ≈ pullback_graph_lift K.
Proof. apply pullback_graph_lift_choice. Qed.

Definition universal_square
  : PredicateReindexF k ∘F PredicateForallAlongF f
    ≅N PredicateForallAlongF v ∘F PredicateReindexF u
  := PredicateForallBCIso H.

Definition existential_square
  : PredicateReindexF k ∘F PredicateExistsF f
    ≅N PredicateExistsF v ∘F PredicateReindexF u
  := PredicateExistsBCIso H.

Example universal_selected_factor (q : Hom X Ω)
  : universal_square.1 q = fst (predicate_forall_base_change H q)
  := eq_refl.

Example existential_selected_inverse (q : Hom X Ω)
  : InvN existential_square.1 existential_square.2 q
    = snd (predicate_exists_base_change H q)
  := eq_refl.

(** Naturality compares the actual entailment maps of both quantifiers. *)

Example universal_naturality (q r : Hom X Ω) (K : q ⊢Ω r)
  : universal_square.1 r
      ∘ fmap (PredicateReindexF k ∘F PredicateForallAlongF f) K
    ≈ fmap (PredicateForallAlongF v ∘F PredicateReindexF u) K
      ∘ universal_square.1 q.
Proof. exact (nat_naturality universal_square.1 K). Qed.

Example existential_naturality (q r : Hom X Ω) (K : q ⊢Ω r)
  : existential_square.1 r
      ∘ fmap (PredicateReindexF k ∘F PredicateExistsF f) K
    ≈ fmap (PredicateExistsF v ∘F PredicateReindexF u) K
      ∘ existential_square.1 q.
Proof. exact (nat_naturality existential_square.1 K). Qed.

Lemma quantifier_rewriting (q r : Hom X Ω) (K : q ≈ r)
  : (∀Ω⟦f; q⟧) ∘ k ≈ ∀Ω⟦v; r ∘ u⟧.
Proof. rewrite K. apply (forall_base_change H). Qed.

Lemma existential_rewriting (q r : Hom X Ω) (K : q ≈ r)
  : (∃Ω[f] q) ∘ k ≈ ∃Ω[v] (r ∘ u).
Proof. rewrite K. apply (exists_base_change H). Qed.

End SuppliedSquare.

(** Both old projection interfaces fit the general comparisons in NatEq. *)

Example existential_projection_compatibility (C : Topos)
    (A : C) {X Y : C} (k : Hom X Y)
  : (PredicateExistsBCIso (product_projection_pullback k A)).1
    ≈N (PredicateExistsProjectionBCIso A k).1.
Proof. apply predicate_exists_bc_projection. Qed.

Example universal_projection_compatibility (C : Topos)
    (A : C) {X Y : C} (k : Hom X Y)
  : (PredicateForallBCIso (product_projection_pullback k A)).1
    ≈N ((InvN (PredicateForallProjectionIso A X).1
          (PredicateForallProjectionIso A X).2
          ∘Nr PredicateReindexF (k × id[A]))
      ∘Nv ((PredicateForallProjectionBCIso A k).1
        ∘Nv (PredicateReindexF k ∘Nl (PredicateForallProjectionIso A Y).1))).
Proof. apply predicate_forall_bc_projection. Qed.
