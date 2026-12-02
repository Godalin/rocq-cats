From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Adjunction
  Cat.Product.Core
  Cat.Limit.Finite
  Topos.Core
  Topos.Sub
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.Exists
  Topos.Forall
  Topos.ForallAlong.

(** One packed topos supplies both adjoints to arbitrary substitution. *)

Section PackedClient.
Context (C : Topos) {X Y : C} (k : Hom X Y).

Definition predicate_adjunctions
  : (PredicateExistsF k ⊣ PredicateReindexF k)
    ∧ (PredicateReindexF k ⊣ PredicateForallAlongF k)
  := (PredicateExistsAdj k, PredicateForallAlongAdj k).

Example universal_object (f : Hom X Ω)
  : PredicateForallAlongF k f = ∀Ω⟦k; f⟧
  := eq_refl.

Example universal_arrow (f g : Hom X Ω) (H : f ⊢Ω g)
  : fmap (PredicateForallAlongF k) H = predicate_forall_along_mono k H
  := eq_refl.

Example universal_unit (r : Hom Y Ω)
  : adj_unit (snd predicate_adjunctions) r = predicate_forall_along_intro k r
  := eq_refl.

Example universal_counit (f : Hom X Ω)
  : adj_counit (snd predicate_adjunctions) f = predicate_forall_along_eval k f
  := eq_refl.

(** Both varying arguments rewrite inside composition with the new Proper. *)

Lemma universal_rewriting (k' : Hom X Y) (Hk : k ≈ k')
    (f f' : Hom X Ω) (Hf : f ≈ f') {Z : C} (u : Hom Z Y)
  : (∀Ω⟦k; f⟧) ∘ u ≈ (∀Ω⟦k'; f'⟧) ∘ u.
Proof. rewrite Hk, Hf. reflexivity. Qed.

(** The explicit graph choice also rewrites without equating graph objects. *)

Lemma graph_rewriting (k' : Hom X Y) (Hk : k ≈ k')
    {Z : C} (u : Hom Z (Y × X))
  : @graph_predicate C _ _ _ (@ProductPullbackEqualizer C _ _) X Y k ∘ u
    ≈ @graph_predicate C _ _ _ (@ProductPullbackEqualizer C _ _) X Y k' ∘ u.
Proof. rewrite Hk. reflexivity. Qed.

End PackedClient.

(** Original projection notation and arbitrary-arrow notation coexist. *)

Example projection_comparison (C : Topos) (A X : C) (f : Hom (X × A) Ω)
  : ∀Ω⟦(π1 : Hom (X × A) X); f⟧ ≈ ∀Ω[A] f.
Proof. apply forall_along_projection. Qed.
