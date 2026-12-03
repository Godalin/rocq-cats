From Cats Require Import
  Cat.Core Cat.Morphism Cat.Product.Core Cat.RelationSpan Cat.RelationSpanMap
  Cat.RelationSpanReflection Topos.Core Topos.RelationSpan Topos.RelationSpanMap
  Topos.QuotientMorphism Topos.RelationSpanMorphism.

(** Reflection over a left inverse has no product or right-inverse premise. *)

Section LeftInverse.
Context {C : Cat} {R A S B Q : C} (r s : Hom R A) (u v : Hom S B)
  (a : Hom A B) (b : Hom B A) (k : Hom S R) (L : b ∘ a ≈ id[A])
  (F : r ∘ k ≈ b ∘ u) (G : s ∘ k ≈ b ∘ v)
  {x y : Hom Q A} (M : relation_span u v (a ∘ x) (a ∘ y)).
Example retained_reverse_factor
  : (relation_span_reflect_linv r s u v a b k L F G M).1 = k ∘ M.1 := eq_refl.
End LeftInverse.

(** Display conversion keeps the caller's actual reflection result. *)

Section ReflectionConversion.
Context {C : Cat} `{HP : !HasProduct C} {R A S B Q : C}
  (r s : Hom R A) (u v : Hom S B) (a : Hom A B)
  (V : ∀ Q (x y : Hom Q A),
    relation_span u v (a ∘ x) (a ∘ y) → relation_span r s x y)
  (x y : Hom Q A) (N : is_factored_through ⟨u,v⟩ ⟨a ∘ x,a ∘ y⟩).
Example retained_reflection
  : (relation_span_pair_reflection r s u v a V x y N).1
      = (V Q x y (pair_factor_relation_span u v N)).1 := eq_refl.
End ReflectionConversion.

(** Reflection obtained from monicity keeps the old selected source factor. *)

Section QuotientCriterion.
Context (C : Topos) {R A S B Q : C} (r s : Hom R A) (u v : Hom S B)
  (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (ES : ∀ Q : C, Equivalence (@relation_span C S B u v Q))
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
  (M : is_mono (RelationSpanQuotientMap r s u v JR JS ER ES a j F G))
  (x y : Hom Q A) (N : relation_span u v (a ∘ x) (a ∘ y)).
Example original_reflected_factor
  : (relation_span_quotient_map_reflect r s u v JR JS ER ES a j F G M x y N).1
      = (quotient_map_reflect (RelationSpanSub r s JR) (RelationSpanSub u v JS)
          (relation_span_sub_equivalence r s JR ER) (relation_span_sub_equivalence u v JS ES)
          a (relation_span_sub_map r s u v JR JS a j F G) M x y
          (relation_span_pair_factor u v N)).1 := eq_refl.

Example actual_reflection_rewrite (x' : Hom Q A) (H : x ≈ x')
  : relation_span r s x' y.
Proof.
  setoid_rewrite <- H.
  exact (relation_span_quotient_map_reflect r s u v JR JS ER ES a j F G M x y N).
Qed.
End QuotientCriterion.
