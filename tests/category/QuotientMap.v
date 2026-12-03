From Cats Require Import
  Cat.Core Cat.Morphism Cat.Product.Core Cat.Subobject
  Topos.Core Topos.Sub Topos.EffectiveEquivalence Topos.QuotientMap.

(** Selected relation factors remain actual data under composition. *)

Section Maps.
Context (C : Topos) {A B D : C}
  (R : Sub (A × A)) (S : Sub (B × B)) (T : Sub (D × D))
  (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x,y⟩))
  (ES : ∀ Q : C, Equivalence (λ x y : Hom Q B, is_factored_through S ⟨x,y⟩))
  (f : Hom A B) (g : Hom B D)
  (F : is_factored_through S ((f × f) ∘ R))
  (G : is_factored_through T ((g × g) ∘ S)).

Example relation_composite_selected
  : (quotient_relation_comp R S T f g F G).1 = G.1 ∘ F.1.
Proof. destruct F as [r Hr], G as [s Hs]. reflexivity. Qed.

Example relation_identity_selected
  : (quotient_relation_id R).1 = id[R] := eq_refl.

Example quotient_square_rewrite {Q W : C} (a b : Hom Q A) (H : a ≈ b)
    (t : Hom (EquivalenceQuotient S) W)
  : (t ∘ (QuotientMap R S ER ES f F ∘ equivalence_quotient R)) ∘ a
    ≈ (t ∘ (equivalence_quotient S ∘ f)) ∘ b.
Proof. rewrite (quotient_map_beta R S ER ES f F), H. reflexivity. Qed.

Example inverse_selected (I : is_iso f)
    (J : is_factored_through R ((I.1 × I.1) ∘ S))
  : (QuotientMapIso R S ER ES f I F J).1
    = QuotientMap S R ES ER I.1 J := eq_refl.

End Maps.

(** Equivalent relation presentations compare by the two original factors,
    not by equality of quotient objects or proof records. *)

Section Presentations.
Context (C : Topos) {A : C} (R S : Sub (A × A))
  (ER : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through R ⟨x,y⟩))
  (ES : ∀ Q : C, Equivalence (λ x y : Hom Q A, is_factored_through S ⟨x,y⟩))
  (H : R ~Sub S).

Example sub_factor_selected
  : (quotient_relation_sub R S (fst H)).1 = (fst H).1.
Proof. destruct H as [[r Hr] [s Hs]]. reflexivity. Qed.

Example presentation_forward_selected
  : (QuotientPresentationIso R S ER ES H).1
    = QuotientMap R S ER ES id (quotient_relation_sub R S (fst H)) := eq_refl.

Example presentation_inverse_selected
  : (QuotientPresentationIso R S ER ES H).2.1
    = QuotientMap S R ES ER id (quotient_relation_sub S R (snd H)) := eq_refl.

End Presentations.
