From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Product.Core
  Cat.ProductPullback
  Cat.Pullback
  Topos.Core
  Topos.PredicateCategory
  Topos.PredicateReindex
  Topos.ForallAlong
  Topos.Exists
  Topos.BeckChevalley
  Topos.BeckChevalleyCoherence.

(** Supplied squares and an independently selected outer witness. *)

Section SuppliedSquares.
Context (C : Topos) {X Y Z P W Q : C}
  {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
  {l : Hom W Z} {a : Hom Q P} {b : Hom Q W}
  (H : is_pullback f k P u v) (K : is_pullback v l Q a b)
  (L : is_pullback f (k ∘ l) Q (u ∘ a) b).

Definition universal_pasted_square
  : PredicateReindexF (k ∘ l) ∘F PredicateForallAlongF f
    ≅N PredicateForallAlongF b ∘F PredicateReindexF (u ∘ a)
  := PredicateForallBCPasteIso H K.

Definition existential_pasted_square
  : PredicateReindexF (k ∘ l) ∘F PredicateExistsF f
    ≅N PredicateExistsF b ∘F PredicateReindexF (u ∘ a)
  := PredicateExistsBCPasteIso H K.

Example universal_selected_reverse (q : Cats.Cat.Core.Hom X Ω)
  : InvN universal_pasted_square.1 universal_pasted_square.2 q
    = PredicateForallBCPasteInvN H K q
  := eq_refl.

Example existential_selected_reverse (q : Cats.Cat.Core.Hom X Ω)
  : InvN existential_pasted_square.1 existential_pasted_square.2 q
    = PredicateExistsBCPasteInvN H K q
  := eq_refl.

Example universal_paste_direct
  : universal_pasted_square.1 ≈N (PredicateForallBCIso L).1.
Proof. apply predicate_forall_bc_pasting. Qed.

Example existential_paste_direct
  : existential_pasted_square.1 ≈N (PredicateExistsBCIso L).1.
Proof. apply predicate_exists_bc_pasting. Qed.

Example universal_inverse_direct
  : InvN universal_pasted_square.1 universal_pasted_square.2
    ≈N InvN (PredicateForallBCIso L).1 (PredicateForallBCIso L).2.
Proof. exact (predicate_forall_bc_pasting_inv H K L). Qed.

Example existential_inverse_direct
  : InvN existential_pasted_square.1 existential_pasted_square.2
    ≈N InvN (PredicateExistsBCIso L).1 (PredicateExistsBCIso L).2.
Proof. exact (predicate_exists_bc_pasting_inv H K L). Qed.

(** The new Proper instance is exercised by a real natural-transformation rewrite. *)

Example paste_rewriting
    (α : PredicateReindexF k ∘F PredicateForallAlongF f
      ⇒ PredicateForallAlongF v ∘F PredicateReindexF u)
    (E : α ≈N (PredicateForallBCIso H).1)
  : PredicateBCPasteN (PredicateForallAlongF f) (PredicateForallAlongF v)
      (PredicateForallAlongF b) α (PredicateForallBCIso K).1
    ≈N (PredicateForallBCIso L).1.
Proof. rewrite E. apply predicate_forall_bc_pasting. Qed.

(** Three arbitrary BC squares exercise every associativity boundary. *)

Context {V R : C} {m : Hom V W} {c : Hom R Q} {d : Hom R V}
  (M : is_pullback b m R c d).

Example existential_three_squares
  : PredicateBCPasteN (PredicateExistsF f) (PredicateExistsF b)
      (PredicateExistsF d) (PredicateExistsBCPasteN H K) (PredicateExistsBCIso M).1
    ≈N ((PredicateExistsF d
        ∘Nl InvN (PredicateReindexEqIso (comp_assoc u a c)).1
          (PredicateReindexEqIso (comp_assoc u a c)).2)
      ∘Nv PredicateBCPasteN (PredicateExistsF f) (PredicateExistsF v)
        (PredicateExistsF d) (PredicateExistsBCIso H).1
        (PredicateExistsBCPasteN K M)
      ∘Nv ((PredicateReindexEqIso (comp_assoc k l m)).1
        ∘Nr PredicateExistsF f)).
Proof. apply predicate_bc_paste_association. Qed.

End SuppliedSquares.

(** Actual product-projection squares supply the outer rectangle. *)

Section ProjectionSquares.
Context (C : Topos) (A : C) {X Y Z : C} (k : Hom Y X) (l : Hom Z Y).

Definition projection_outer_square
  : is_pullback (π1 : Hom (X × A) X) (k ∘ l) (Z × A)
      ((k × id[A]) ∘ (l × id[A])) π1.
Proof.
  assert (E : (k ∘ l) × id[A] ≈ (k × id[A]) ∘ (l × id[A])).
  { rewrite <- cross_comp, comp_id_l. reflexivity. }
  exact (pullback_congr (reflexivity _) (reflexivity _) E (reflexivity _)
    (product_projection_pullback (k ∘ l) A)).
Defined.

Example projection_universal_pasting
  : PredicateForallBCPasteN
      (product_projection_pullback k A) (product_projection_pullback l A)
    ≈N (PredicateForallBCIso projection_outer_square).1.
Proof. apply predicate_forall_bc_pasting. Qed.

Example projection_existential_pasting
  : PredicateExistsBCPasteN
      (product_projection_pullback k A) (product_projection_pullback l A)
    ≈N (PredicateExistsBCIso projection_outer_square).1.
Proof. apply predicate_exists_bc_pasting. Qed.

Definition projection_identity_square
  : is_pullback (π1 : Hom (X × A) X) id[X] (X × A) id[X × A] π1
  := pullback_congr (reflexivity _) (reflexivity _) (@cross_id C _ X A)
      (reflexivity _) (product_projection_pullback id[X] A).

Example projection_universal_unit
  : PredicateBCUnitN (PredicateForallAlongF (π1 : Hom (X × A) X))
      (PredicateForallBCIso projection_identity_square).1
    ≈N IdN.
Proof. apply predicate_forall_bc_unit. Qed.

Example projection_existential_unit
  : PredicateBCUnitN (PredicateExistsF (π1 : Hom (X × A) X))
      (PredicateExistsBCIso projection_identity_square).1
    ≈N IdN.
Proof. apply predicate_exists_bc_unit. Qed.

End ProjectionSquares.
