From Cats Require Import
  Cat.Core Cat.Morphism Cat.Isomorphism Cat.Product.Core Cat.Pullback Cat.Subobject
  Topos.Core Topos.Sub Topos.ImageStability Topos.EffectiveEquivalence
  Topos.QuotientMap Topos.QuotientMorphism.

(** The new mono view retains the accepted quotient map. *)

Section Criteria.
Context (C : Topos) {A B : C} (R : Sub (A × A)) (S : Sub (B × B))
  (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x,y⟩))
  (ES : ∀ Q : C, Equivalence (λ x y : Hom Q B, is_factored_through S ⟨x,y⟩))
  (f : Hom A B) (F : is_factored_through S ((f × f) ∘ R))
  (E : is_epi (equivalence_quotient S ∘ f))
  (V : ∀ Q (x y : Hom Q A),
    is_factored_through S ⟨f ∘ x,f ∘ y⟩ → is_factored_through R ⟨x,y⟩).

Example mono_view_selected
  : (QuotientMapMono R S ER ES f F V : Hom _ _)
    = QuotientMap R S ER ES f F := eq_refl.

Definition covered_inverse := QuotientMapCoveredIso R S ER ES f F E V.

(** Compare independent inverse constructions through the general uniqueness
    law, not native equality of inverse maps or proof records. *)

Example inverse_comparison (I : is_iso f)
    (G : is_factored_through R ((I.1 × I.1) ∘ S))
  : covered_inverse.1 ≈ (QuotientMapIso R S ER ES f I F G).1.
Proof.
  exact (inverse_unique (QuotientMap R S ER ES f F) _ _
    (fst covered_inverse.2) (snd (QuotientMapIso R S ER ES f I F G).2)).
Qed.

(** Read an actual source relation factor and rewrite its equation in a
    larger context, keeping the original source relation object. *)

Example reflected_factor_rewrite {Q D : C} (x x' y : Hom Q A) (H : x ≈ x')
    (t : Hom (A × A) D) (G : is_factored_through S ⟨f ∘ x,f ∘ y⟩)
  : t ∘ ⟨x',y⟩ ≈ (t ∘ R) ∘
      (quotient_map_reflect R S ER ES f F (quotient_map_mono R S ER ES f F V) x y G).1.
Proof.
  pose (d := quotient_map_reflect R S ER ES f F
    (quotient_map_mono R S ER ES f F V) x y G).
  assert (K : ⟨x,y⟩ ≈ R ∘ d.1) by exact d.2.
  change (t ∘ ⟨x',y⟩ ≈ (t ∘ R) ∘ d.1).
  rewrite <- H, K, comp_assoc. reflexivity.
Qed.

End Criteria.

(** A supplied pullback of an epi supplies the base epi for quotienting. *)

Definition pullback_projection_quotient_epi (C : Topos) {A B Z P : C}
    {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
    (H : is_pullback e k P u v) (E : is_epi e)
    (R : Sub (P × P)) (S : Sub (Z × Z))
    (ER : ∀ Q : C, Equivalence (λ x y : Hom Q P, is_factored_through R ⟨x,y⟩))
    (ES : ∀ Q : C, Equivalence (λ x y : Hom Q Z, is_factored_through S ⟨x,y⟩))
    (F : is_factored_through S ((v × v) ∘ R))
  : is_epi (QuotientMap R S ER ES v F)
  := quotient_map_of_epi R S ER ES v F (topos_pullback_epi H E).
