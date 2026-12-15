From Cats Require Import
  Order.Presentation
  Cat.CatCat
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

(** The two parent paths select exactly the same category. *)

Section Skeletal.
Universes e o h p l.
Constraint e < o, o < h, h < p, p < l.
Context (C : SkeletalThinCat@{e o h p l}).

Example shared_parent
  : (SkeletalThinCatToThinCat C : Cat)
  = (SkeletalThinCatToSkeletalCat C : Cat)
  := eq_refl.

Example selected_equality (x y : C)
  : carrier_equiv (ThinPoset C) x y = (x ≈₀ y)
  := eq_refl.

Example selected_transport (x y : C) (u : x ≈₀ y)
  : @leq_of_equiv (ThinPoset C) _ _ x y u = ob_eq_hom u
  := eq_refl.

Example arrow_roundtrip (x y : C) (f : Hom x y)
  : fmap (ThinRecoveryF C) (fmap (ThinComparisonF C) f) = f
  := eq_refl.

Definition separated_equivalence
  : Posets@{_ _ _ _ o e h}
    ≃C SkeletalThinCats@{_ _ _ _ _ _ _ _ e o h p l}
  := poset_thin_equiv.

End Skeletal.

(** The same two unequal representatives are equal in the coarse
    poset. Skeletality uses exactly this selected equality. *)

Example distinct_representatives
  : @ObEq (PosetThinCat coarse) _ 0 1
  := (tt,tt).

Example fine_not_skeletal
  : ¬ @IsSkeletal (PreorderCatAt (@leq fine _))
        (OrderCatAt_HasObEq fine).
Proof.
  intro H. pose proof (@ob_eq_of_iso _ _ H _ _ unequal_isomorphic) as E.
  discriminate E.
Qed.
