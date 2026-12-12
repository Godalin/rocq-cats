From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Product.Core
  Cat.ProductPullback
  Cat.Pullback
  Topos.Core
  Topos.Sub
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.ForallAlong
  Topos.Exists
  Topos.QuantifierComposition
  Topos.BeckChevalley
  Topos.BeckChevalleyVertical.

(** Actual quantifier functors on the one set of choices stored by a Topos. *)

Section ComposedQuantifiers.
Context (C : Topos) {W X Y Z : C}
  (k : Hom W X) (l : Hom X Y) (m : Hom Y Z).

Definition universal_composite
  : PredicateForallAlongF l ∘F PredicateForallAlongF k
    ≅N PredicateForallAlongF (l ∘ k)
  := PredicateForallAlongCompIso k l.

Definition existential_composite
  : PredicateExistsF l ∘F PredicateExistsF k ≅N PredicateExistsF (l ∘ k)
  := PredicateExistsCompIso k l.

Example universal_selected_factor (p : Hom W Ω)
  : universal_composite.1 p = fst (predicate_forall_along_comp k l p)
  := eq_refl.

Example existential_selected_reverse (p : Hom W Ω)
  : InvN existential_composite.1 existential_composite.2 p
    = snd (predicate_exists_comp k l p)
  := eq_refl.

Example universal_composite_naturality (p q : Hom W Ω) (h : p ⊢Ω q)
  : universal_composite.1 q ∘ fmap (PredicateForallAlongF l ∘F PredicateForallAlongF k) h
    ≈ fmap (PredicateForallAlongF (l ∘ k)) h ∘ universal_composite.1 p.
Proof. exact (nat_naturality universal_composite.1 h). Qed.

Example existential_composite_naturality (p q : Hom W Ω) (h : p ⊢Ω q)
  : existential_composite.1 q ∘ fmap (PredicateExistsF l ∘F PredicateExistsF k) h
    ≈ fmap (PredicateExistsF (l ∘ k)) h ∘ existential_composite.1 p.
Proof. exact (nat_naturality existential_composite.1 h). Qed.

Example universal_composite_rewriting (p q : Hom W Ω) (E : p ≈ q)
  : ∀Ω⟦l; ∀Ω⟦k; p⟧⟧ ≈ ∀Ω⟦l ∘ k; q⟧.
Proof. rewrite E. apply forall_along_comp. Qed.

Example existential_composite_rewriting (p q : Hom W Ω) (E : p ≈ q)
  : ∃Ω[l] (∃Ω[k] p) ≈ ∃Ω[l ∘ k] q.
Proof. rewrite E. apply exists_comp. Qed.

Example existential_units
  : ((PredicateExistsEqIso (comp_id_l k)).1
      ∘Nv (PredicateExistsCompIso k id[X]).1)
    ≈N ((CompF_id_l (PredicateExistsF k)).1
      ∘Nv ((PredicateExistsIdIso X).1 ∘Nr PredicateExistsF k)).
Proof. apply predicate_exists_unit_left. Qed.

Example universal_association
  : ((PredicateForallAlongCompIso k (m ∘ l)).1
      ∘Nv ((PredicateForallAlongCompIso l m).1 ∘Nr PredicateForallAlongF k))
    ≈N (InvN (PredicateForallAlongEqIso (comp_assoc m l k)).1
        (PredicateForallAlongEqIso (comp_assoc m l k)).2
      ∘Nv (PredicateForallAlongCompIso (l ∘ k) m).1
      ∘Nv (PredicateForallAlongF m ∘Nl (PredicateForallAlongCompIso k l).1)
      ∘Nv (CompF_assoc (PredicateForallAlongF m)
        (PredicateForallAlongF l) (PredicateForallAlongF k)).1).
Proof. apply predicate_forall_along_association. Qed.

End ComposedQuantifiers.

(** Stacked product-projection squares are actual inputs to vertical pasting. *)

Section ProductSquares.
Context (C : Topos) (A B : C) {X Y : C} (k : Hom Y X).

Definition iterated_universal_square
  : PredicateReindexF k
      ∘F PredicateForallAlongF ((π1 : Hom (X × A) X) ∘ (π1 : Hom ((X × A) × B) (X × A)))
    ≅N PredicateForallAlongF ((π1 : Hom (Y × A) Y) ∘ (π1 : Hom ((Y × A) × B) (Y × A)))
      ∘F PredicateReindexF ((k × id[A]) × id[B])
  := PredicateForallBCVerticalIso (product_projection_pullback k A)
      (product_projection_pullback (k × id[A]) B).

Definition iterated_existential_square
  := PredicateExistsBCVerticalIso (product_projection_pullback k A)
      (product_projection_pullback (k × id[A]) B).

Example iterated_universal_direct
  : iterated_universal_square.1
    ≈N (PredicateForallBCIso (pullback_comp (product_projection_pullback k A)
      (product_projection_pullback (k × id[A]) B))).1.
Proof. exact (predicate_forall_bc_vertical _ _). Qed.

Example iterated_existential_inverse
  : InvN iterated_existential_square.1 iterated_existential_square.2
    ≈N InvN (PredicateExistsBCIso (pullback_comp (product_projection_pullback k A)
      (product_projection_pullback (k × id[A]) B))).1
      (PredicateExistsBCIso (pullback_comp (product_projection_pullback k A)
        (product_projection_pullback (k × id[A]) B))).2.
Proof. exact (predicate_exists_bc_vertical_inv _ _). Qed.

End ProductSquares.
