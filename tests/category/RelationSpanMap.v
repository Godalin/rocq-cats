From Cats Require Import
  Cat.Core Cat.Morphism Cat.Product.Core Cat.RelationSpan Cat.RelationSpanMap
  Topos.Core Topos.RelationSpan Topos.RelationSpanMap.

(** Raw mapping keeps the actual factor and needs no products. *)

Section RawMapping.
Context {C : Cat} {R A S B Q : C} (r s : Hom R A) (u v : Hom S B)
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
  {x y : Hom Q A} (M : relation_span r s x y).
Example mapped_factor
  : (relation_span_map r s u v a j F G M).1 = j ∘ M.1 := eq_refl.
Example target_rewrite (x' : Hom Q B) (H : a ∘ x ≈ x')
  : relation_span u v x' (a ∘ y).
Proof. setoid_rewrite <- H. exact (relation_span_map r s u v a j F G M). Qed.
End RawMapping.

(** The product bridge stores j, not a freshly reflected factor. *)

Section DisplayedMapping.
Context {C : Cat} `{HP : !HasProduct C} {R A S B : C}
  (r s : Hom R A) (u v : Hom S B) (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s).
Example displayed_factor : (relation_span_sub_map r s u v JR JS a j F G).1 = j := eq_refl.
End DisplayedMapping.

(** Quotient boundaries rewrite actual arrows and keep the specified reverse. *)

Section QuotientMapping.
Context (C : Topos) {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (ES : ∀ Q : C, Equivalence (@relation_span C S B u v Q))
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s).
Example quotient_beta_rewrite {Q : C} (x y : Hom Q A) (H : x ≈ y)
  : (RelationSpanQuotientMap r s u v JR JS ER ES a j F G ∘ relation_span_quotient r s JR) ∘ x
      ≈ (relation_span_quotient u v JS ∘ a) ∘ y.
Proof. rewrite relation_span_quotient_map_beta, H. reflexivity. Qed.
Context (I : is_iso a) (k : Hom S R)
  (H : r ∘ k ≈ I.1 ∘ u) (K : s ∘ k ≈ I.1 ∘ v).
Example specified_reverse
  : (RelationSpanQuotientMapIso r s u v JR JS ER ES a j F G I k H K).1
      = RelationSpanQuotientMap u v r s JS JR ES ER I.1 k H K := eq_refl.
End QuotientMapping.
