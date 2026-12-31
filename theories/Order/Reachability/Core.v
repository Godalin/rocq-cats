From Cats Require Export
  Order.Presentation.
From Cats.Cat Require Import
  Core
  Functor.Core
  Isomorphism
  Natural.

#[local]
Open Scope order_scope.
#[local]
Open Scope hom_scope.

(** * Reachability

    Keep each arrow as a witness of comparison. Two objects
    agree when there are arrows both ways. Their composites
    need not be identities in the original category. *)

(** * 可达性

    每条箭头都是比较见证。对象间双向存在箭头即视为相等，
    不要求它们在原范畴中的复合为恒等。 *)

Definition ReachPoset (C : Cat)
  : Poset.
Proof.
  refine (@PosetOfRelation C (@Hom C) _).
  split.
  - exact (λ _, id).
  - exact (λ _ _ _ f g, g ∘ f).
Defined.

Definition ReachPosetUnit (C : Cat)
  : Fct C (OrderCatAt (ReachPoset C))
  := @ThinF C (OrderCatAt (ReachPoset C)) _
    (λ X, X) (λ _ _ f, f).

(** Functors into a poset factor through the same
    monotone map. Natural isomorphism becomes exactly
    pointwise equality of these maps. *)

(** 到偏序的函子分解为底层单调映射。自然同构恰好对应
    这些映射的逐点相等。 *)

Section Factorization.
Context {C : Cat} {P : Poset}.

Definition reach_map_of_fct (F : Fct C (OrderCatAt P))
  : MonotoneMapS (ReachPoset C) P.
Proof.
  assert (m : is_monotone (ReachPoset C) P F).
  { exact (λ x y h, fmap F h). }
  exact (monotone_resp m; m).
Defined.

Definition ReachFactorF (g : MonotoneMapS (ReachPoset C) P)
  : Fct (OrderCatAt (ReachPoset C)) (OrderCatAt P)
  := @ThinF (OrderCatAt (ReachPoset C)) (OrderCatAt P) _
    g.1 g.2.

Definition reach_factorization (F : Fct C (OrderCatAt P))
    (g : MonotoneMapS (ReachPoset C) P)
  : ReachFactorF g ∘F ReachPosetUnit C ≅N F
    ↔ g ≈S reach_map_of_fct F.
Proof.
  split.
  - intros [α i] x. exact (leq_antisym _ _ (α x) (i x).1).
  - intro h. apply thin_nat_iso. intro x.
    destruct (fst (poset_equiv _ _) (h x)) as [i j].
    exists i, j. split; exact tt.
Defined.

End Factorization.
