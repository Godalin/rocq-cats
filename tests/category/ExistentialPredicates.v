From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Adjunction
  Topos.Core
  Topos.Sub
  Topos.Representation
  Topos.Conjunction
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.Exists.

(** Packed Topos clients infer one shared set of selected components. *)

Section PackedClient.
Context (C : Topos) {X Y : C} (k : Hom X Y).

Definition existential_left_adjoint
  : PredicateExistsF k ⊣ PredicateReindexF k
  := PredicateExistsAdj k.

Example existential_object (f : Hom X Ω)
  : PredicateExistsF k f = ∃Ω[k] f
  := eq_refl.

Example existential_arrow (f g : Hom X Ω) (H : f ⊢Ω g)
  : fmap (PredicateExistsF k) H = predicate_exists_mono k H
  := eq_refl.

Example existential_unit (f : Hom X Ω)
  : adj_unit existential_left_adjoint f = predicate_exists_intro k f
  := eq_refl.

Example existential_counit (q : Hom Y Ω)
  : adj_counit existential_left_adjoint q = predicate_exists_eval k q
  := eq_refl.

(** Rewrite the new operation under composition, using both varying
    arguments and the inferred Proper instance. *)

Lemma existential_rewriting (k' : Hom X Y) (Hk : k ≈ k')
    (f f' : Hom X Ω) (Hf : f ≈ f') {Z : C} (u : Hom Z Y)
  : (∃Ω[k] f) ∘ u ≈ (∃Ω[k'] f') ∘ u.
Proof. rewrite Hk, Hf. reflexivity. Qed.

(** Frobenius requires no extra equalizer choice in a consumer. *)

Example existential_frobenius (f : Hom X Ω) (q : Hom Y Ω)
  : ∃Ω[k] (f ∧Ω (q ∘ k)) ≈ (∃Ω[k] f) ∧Ω q.
Proof. apply exists_predicate_frobenius. Qed.

End PackedClient.
