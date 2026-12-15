From Cats Require Import
  Order.Category
  Cat.CatCat
  Cat.Induced
  Instance.Nat.Order
  Instance.Set.Nat.

Local Open Scope order_scope.

(** Equality and comparison witnesses may each exceed the other. *)

Section Levels.
Universes u p r.
Constraint u < p, p < r.
Context (P : Preorder@{p r u}) (Q : Poset@{u p r})
    (F : Fct (OrderCat P) (OrderCat Q)).

Definition recovered_map : MonotoneMapS P Q
  := order_map_of_fct F.

Definition recovered_iso : MonotoneF recovered_map.2 ≅N F
  := order_fct_roundtrip F.

Definition recovered_witness (x y : P) (h : x ≤ y)
  : recovered_map.2 x y h = fmap F h
  := eq_refl.

Example rewrite_order (x y z : P) (E : x ≈S y) (h : z ≤ x)
  : z ≤ y.
Proof. rewrite <- E. exact h. Qed.

(** Fullness returns the original action even at separated levels. *)

Context (R : Poset@{r u p}) (G : Fct (OrderCat R) (OrderCat R)).

Definition preimage : Hom[Posets] R R
  := (fst poset_cat_fully_faithful R R G).1.

Example preimage_action (x y : R) (h : x ≤ y)
  : fmap (fmap PosetCatF (X := R) (Y := R) preimage) h
  = fmap G h
  := eq_refl.

End Levels.

(** The new presentation computes on the original category of naturals. *)

Definition successor : Fct NatOrderCat NatOrderCat
  := MonotoneF succ_monotone.

Example successor_step (n m : nat) (h : NatLe n m)
  : fmap successor (X := n) (Y := m) h = h
  := eq_refl.

(** Give the same total relation two different equalities. The identity
    on representatives is monotone but fails to respect equality from
    the indiscrete setoid to the discrete one. *)

Definition coarse : Poset
  := @PosetOfRelation nat _ (codiscrete_preorder nat).

Program Definition fine : Preorder
  := MakePreorder NatS {|leq _ _ := unit|}
       {|leq_of_equiv _ _ _ := tt
       ; leq_trans _ _ _ _ _ := tt
       |}.

Definition comparison_only : is_monotone coarse fine (λ x, x)
  := λ _ _ h, h.

Example unequal_isomorphic : 0 ≅[OrderCat fine] 1
  := snd (@order_iso fine 0 1) (tt,tt).

Example equality_fails
  : ¬ Proper (carrier_equiv coarse ==> carrier_equiv fine)
        (λ x : coarse, x).
Proof.
  intro H. pose proof (H 0 1 (tt,tt)) as E. discriminate E.
Qed.
