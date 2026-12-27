From Stdlib Require Import
  PArith.BinPos
  ZArith.ZArith.
From Cats Require Import
  Order.Presentation
  Order.EquationalLattice
  Order.Divisibility
  Order.PositiveCone
  Order.Bounds
  Order.Heyting
  Cat.Adjunction
  Cat.Monad.Adjunction
  Cat.CatCat
  Cat.Diagram.Core
  Cat.Limit.Core
  Cat.Colimit.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Coproduct.Core
  Cat.Exponential.Core
  Cat.CCC.Core
  Cat.Equalizer
  Cat.Pullback
  Topos.Sub
  Topos.PredicateOrder
  Topos.Conjunction
  Topos.Implication
  Topos.Heyting
  Data.Bool.Order
  Data.Integer.Order
  Order.Predicate
  Order.Filter
  Order.Closure
  Data.Nat.Order
  Data.Nat.Divisibility
  Data.Nat.Lattice.

Local Open Scope order_scope.

(** Independent algebraic and order branches share the chosen
    equality by projection, without transporting either structure. *)

Example same_base (X : OrderedAbGroup)
  : MagmaToSetC (OrderedAbGroupToAbGroup X)
    = PreorderToSetC (OrderedAbGroupToPoset X)
  := eq_refl.

(** Reconstructing an order on a fixed group must use the chosen
    cone even in the presence of another order on the same setoid. *)

Section ConeSelection.
Universes u p l r a.
Constraint r < u, u < p, p < l, l < a.
Context (G : OrderedAbGroup@{u p l r})
  (P : PositiveCone@{u p l a _ _ _} G).

Definition chosen_order
  : OrderedAbGroup@{u p l a}
  := OrderedAbGroupOfCone P.

Example selected_comparison (x y : G)
  : (x ≤[chosen_order] y) = cone_leq P x y
  := eq_refl.

Fail Definition different_comparison (x y : G)
  : (x ≤ y) = cone_leq P x y
  := eq_refl.

Example original_order (x y : G)
  : x ≤[OrderedAbGroupOfCone (ConeOfOrder G)] y ↔ x ≤ y
  := order_cone_roundtrip G x y.

End ConeSelection.

(** Composing integer comparisons adds the stored distances.
    Neither comparison proof needs to reduce. *)

Section IntegerDistances.
Local Open Scope Z_scope.
Context (h : (-3 <= 2)%Z) (k : (2 <= 6)%Z).

Example distance_across_zero
  : (snd (integer_le_iff (-3) 2) h).1 = 5%nat
  := eq_refl.

Example composite_distance
  : (leq_trans (S := IntegerOrder) (-3) 2 6
      (snd (integer_le_iff (-3) 2) h)
      (snd (integer_le_iff 2 6) k)).1 = 9%nat
  := eq_refl.

Example sum_distance
  : (bop_monotone (S := IntegerOrder) (-3) 2 2 6
      (snd (integer_le_iff (-3) 2) h)
      (snd (integer_le_iff 2 6) k)).1 = 9%nat
  := eq_refl.

End IntegerDistances.

(** Equality and comparison witnesses may each exceed the other. *)

Section Levels.
Universes u p r.
Constraint u < p, p < r.
Context (P : Preorder@{p r u}) (Q : Poset@{u p r})
    (F : Fct (OrderCat P) (OrderCat Q)).

(** Reversing the order and reversing the category retain
    the same comparison witness. *)

Example dual_arrow (x y : P) (h : x ≤[P^od] y)
  : (h : Hom[OrderCat P^od] x y) = (h : Hom[(OrderCat P)^op] x y)
  := eq_refl.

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

Definition preimage : Hom[PosetCat] R R
  := (fst poset_cat_fully_faithful R R G).1.

Example preimage_action (x y : R) (h : x ≤ y)
  : fmap (fmap PosetCatF (X := R) (Y := R) preimage) h
  = fmap G h
  := eq_refl.

End Levels.

(** Reflection changes equality without changing a comparison.
    The additive or multiplicative factor is computational data. *)

Section ReflectionLevels.
Universes u p l r.
Constraint u < p, p < r.
Context (P : Preorder@{u p r}) (Q : Poset@{r u p})
  (f : MonotoneMapS P Q).

Example lifted_value (x : P)
  : (reflection_lift P f.1 f.2).1 x = f.1 x
  := eq_refl.

Example lifted_comparison (x y : P) (h : x ≤ y)
  : (reflection_lift P f.1 f.2).2 x y h = f.2 x y h
  := eq_refl.

Context (M N : Monoid@{u p l}) (g : MonoidMap M N).

Definition factor_order
  : Preorder@{u p r}
  := DivisibilityF M.

Example mapped_factor (x y : M) (h : x ≤[factor_order] y)
  : ((fmap DivisibilityF (X := M) (Y := N) g).2 x y h).1 = g h.1
  := eq_refl.

End ReflectionLevels.

(** The factor algorithms do not inspect the arithmetic proofs. *)

Example difference_computes (h : NatLe 3 8)
  : (snd (nat_add_divides 3 8) h).1 = 5
  := eq_refl.

Example sum_of_differences (h : NatLe 3 8) (k : NatLe 2 5)
  : (bop_monotone (S := DivisibilityOrderedMonoid NatAddition)
       3 8 2 5 (snd (nat_add_divides 3 8) h)
       (snd (nat_add_divides 2 5) k)).1 = 8
  := eq_refl.

Example quotient_computes (h : Pos.divide 3 12)
  : (snd (positive_divides 3 12) h).1 = 4%positive
  := eq_refl.

(** The induced comparison may live strictly above equality.
    The round trip retains both the join and the action of a map. *)

Section JoinLevels.
Universes u p r.
Constraint u < p, p < r.
Context (P : JoinSemilattice@{u p r}).

Definition recovered_join
  : JoinSemilattice@{u p r}
  := JoinOrderF (JoinAlgebraF P).

Example recovered_join_value (x y : P)
  : @join recovered_join _ _ x y = x ⊔ y
  := eq_refl.

Definition recovered_comparison (x y : P)
  : x ≤ y ↔ x ≤[recovered_join] y
  := leq_iff_join P x y.

Example recovered_join_map
    (f : Hom[JoinSemilatticeCat] P P) (x : P)
  : fmap JoinOrderF (fmap JoinAlgebraF f) x = f x
  := eq_refl.
End JoinLevels.

(** The order view has both operations on the same carrier. Each
    group of three laws must belong to its own semilattice. *)

Section LatticeLevels.
Universes u p r.
Constraint u < p, p < r.
Context (P Q : Lattice@{u p r}).
Let E := EquationsOfLattice P.
Let J := SemilatticeOfJoin P.
Let M := SemilatticeOfMeet P.

Example sup_laws
  : SupSemilattice E = J
  := eq_refl.

Example inf_laws
  : InfSemilattice E = M
  := eq_refl.

Definition recovered_lattice
  : Lattice@{u p r}
  := LatticeOrderF (LatticeAlgebraF P).

Example retained_join (x y : P)
  : @join recovered_lattice _ _ x y = x ⊔ y
  := eq_refl.

Example retained_meet (x y : P)
  : @meet recovered_lattice _ _ x y = x ⊓ y
  := eq_refl.

Definition retained_order (x y : P)
  : x ≤ y ↔ x ≤[recovered_lattice] y
  := lattice_order_roundtrip P x y.

Context (f : Hom[LatticeCat] P Q).

Example retained_lattice_map (x : P)
  : fmap LatticeOrderF (fmap LatticeAlgebraF f) x = f x
  := eq_refl.

Example preserves_join (x y : P)
  : f (x ⊔ y) ≈S (f x : Q) ⊔ f y.
Proof. exact (map_join (lattice_join_map f) x y). Qed.

Example preserves_meet (x y : P)
  : f (x ⊓ y) ≈S (f x : Q) ⊓ f y.
Proof. exact (map_meet (lattice_meet_map f) x y). Qed.

Example retained_meet_map (x : P)
  : fmap MeetOrderF (fmap MeetAlgebraF (lattice_meet_map f)) x = f x
  := eq_refl.

End LatticeLevels.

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

Example unequal_isomorphic : 0%nat ≅[OrderCat fine] 1%nat
  := snd (@order_iso fine 0%nat 1%nat) (tt,tt).

Example equality_fails
  : ¬ Proper (carrier_equiv coarse ==> carrier_equiv fine)
        (λ x : coarse, x).
Proof.
  intro H. pose proof (H 0%nat 1%nat (tt,tt)) as E. discriminate E.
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
  : PosetCat@{_ _ _ _ o e h}
    ≃C SkeletalThinCatCat@{_ _ _ _ _ _ _ _ e o h p l}
  := poset_thin_equiv.

End Skeletal.

(** The same two unequal representatives are equal in the coarse
    poset. Skeletality uses exactly this selected equality. *)

Example distinct_representatives
  : @ObEq (PosetThinCat coarse) _ 0%nat 1%nat
  := (tt,tt).

Example fine_not_skeletal
  : ¬ @IsSkeletal (PreorderThinCatAt (@leq fine _))
        (OrderCatAt_HasObEq fine).
Proof.
  intro H. pose proof (@ob_eq_of_iso _ _ H _ _ unequal_isomorphic) as E.
  discriminate E.
Qed.

(** The two paths share the very same order. Each mediator reduces to
    the input bound witness even at independent universe levels. *)

Section FiniteBounds.
Universes u e r.
Constraint u < e, e < r.
Context (P : Poset@{u e r}) `{!HasLattice P}
    `{!HasTop P} `{!HasBottom P}.

Example rewrite_bounds (x y z : P) (E : x ≈S y)
  : (x ⊔ z) ⊓ x ≈S (y ⊔ z) ⊓ y.
Proof. rewrite E. reflexivity. Qed.

Example pairing_witness (x y z : P) (f : z ≤ x) (g : z ≤ y)
  : @Cat.Product.Core.pair (OrderCat P) (OrderCat_HasProduct P) x y z f g
  = leq_meet f g
  := eq_refl.

Example copairing_witness (x y z : P) (f : x ≤ z) (g : y ≤ z)
  : @copair (OrderCat P) (OrderCat_HasCoproduct P) x y z f g
  = join_leq f g
  := eq_refl.

Example recovered_top
  : @top P _ (@HasTopOfTerminal P (OrderCat_HasTerminal P)) = (⊤ : P)
  := eq_refl.

Example recovered_bottom
  : @bottom P _ (@HasBottomOfInitial P (OrderCat_HasInitial P)) = (⊥ : P)
  := eq_refl.

End FiniteBounds.

Example shared_order (L : BoundedDistributiveLattice)
  : (BoundedDistributiveLatticeToBoundedLattice L : Poset)
  = (BoundedDistributiveLatticeToDistributiveLattice L : Poset)
  := eq_refl.

Example natural_product
  : @Prod NatOrderCat (OrderCat_HasProduct NatLattice) 4 7 = 4
  := eq_refl.

Example natural_coproduct
  : @Coprod NatOrderCat (OrderCat_HasCoproduct NatLattice) 4 7 = 7
  := eq_refl.

(** Small families do not require indices as large as the carrier. *)

Section SmallFamilies.
Universes i u e r.
Constraint i < u, u < r, r < e.
Context (P : CompleteLattice@{u e r i}).

Let B := CompleteLatticeToBoundedLattice P.

Example binary_meet (x y : P)
  : @meet B _ _ x y = ameet (λ b : bool, if b then x else y)
  := eq_refl.

Example empty_join
  : @bottom B _ _ = ajoin (λ i : Empty_set, match i with end : P)
  := eq_refl.

Context (J : Cat@{i u r e e}) (D : Fct J (OrderCat P)).

Example diagram_mediator (x : OrderCat P) (κ : x ⇒Δ D)
  : @limit_lift J (OrderCat P) D (OrderCat_HasLimit P D) x κ
  = leq_ameet D x (λ j, κ j)
  := eq_refl.

Example diagram_comediator (x : OrderCat P) (κ : D ⇒∇ x)
  : @colimit_desc J (OrderCat P) D (OrderCat_HasColimit P D) x κ
  = ajoin_leq D x (λ j, op_cone κ j)
  := eq_refl.

End SmallFamilies.

(** Fixed points need room for a representative and an order witness,
    but even a larger equality universe is immaterial. *)

Section FixedPoints.
Universes u e r.
Constraint u < r, r < e.
Context (P : CompleteLattice@{u e r r}) (f : P → P)
    (H : is_monotone P P f).

Example least_fixed : f (least_fixed_point f) ≈S least_fixed_point f
  := least_fixed_point_eq f H.

Example greatest_fixed : f (greatest_fixed_point f) ≈S greatest_fixed_point f
  := greatest_fixed_point_eq f H.

End FixedPoints.

(** The existential witness, including its chosen index, survives the
    adjunction and the closure construction. *)

Section Quantifiers.
Context {X I : Type} (P : PredicatePoset (X * I)).
Let H := @exists_galois X I.
Let A := GaloisAdj H.

Example witness_index (x : X) (i : I) (p : P (x,i))
  : (galois_unit H P (x,i) p).1 = i
  := eq_refl.

Example adjunction_index (x : X) (i : I) (p : P (x,i))
  : (fst (adj_galois A P (exists_predicate P))
       (λ _ s, s) (x,i) p).1 = i
  := eq_refl.

Example closure_action
  : ClosOfMonad (AdjMonad A) P = GaloisClos H P
  := eq_refl.

Example closure_inverse
  : @is_iso _ _ _ (μ[AdjMonad A] P)%monad
  := preorder_monad_mul_iso (AdjMonad A) P.

Example reflected_closure
  : ClosOfMonad (ClosMonad (GaloisClos H)) P = GaloisClos H P
  := eq_refl.

End Quantifiers.

(** Implication and its chosen transpose survive both conversions. *)

Section Implication.
Universes u r e.
Constraint u < r, r < e.
Context (H : HeytingAlgebra@{u e r}).

Example recover_imply (x y : H)
  : @imply H _ _ (@HasImplicationOfExp H _ (OrderCat_HasExponential H))
      x y
  = (x ⇒ₕ y)
  := eq_refl.

Example curry_comparison (x y z : H) (h : z ⊓ x ≤ y)
  : @Exponential.Core.curry (HeytingCCC H) _ _ x y z h = leq_imply h
  := eq_refl.

Example rewrite_imply (x x' y : H) (E : x ≈S x')
  : (x ⇒ₕ y) ≈S (x' ⇒ₕ y).
Proof. rewrite E. reflexivity. Qed.

End Implication.

Example bool_exp_true
  : @exp (HeytingCCC BoolAlgebra) _ _ false false = true
  := eq_refl.

Example bool_exp_false
  : @exp (HeytingCCC BoolAlgebra) _ _ false true = false
  := eq_refl.

(** Transpose the original classifier factor, with all choices fixed. *)

Section Classifier.
Context {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
    `{HP : !HasProduct C} `{HE : !HasEqualizer C}
    `{HX : !HasExponential HP} {X : C} (r f g : Hom X Ω).

Example curry_predicate (h : r ∧Ω f ⊢Ω g)
  : @Exponential.Core.curry (HeytingCCC (ClassifierHeyting X)) _ _ f g r h
  = fst (predicate_implication_universal r f g) h
  := eq_refl.

End Classifier.

(** Large comparisons do not force large membership witnesses.
    The bounds compute without inspecting the closure proofs. *)

Section UpperSets.
Universes u e r m.
Constraint Set < m, m < r, r < u, u < e.
Context (P : Preorder@{u e r}) (I : Type@{m})
  (F : I → UpperSet@{u e r m} P) (x : P).

Let L : CompleteLattice@{_ _ _ m} := UpperSetLattice P.

Example upper_meet_membership
  : ameet (S := L) F x = (∀ i, F i x)
  := eq_refl.

Example upper_join_membership
  : ajoin (S := L) F x = (∃ i, F i x)
  := eq_refl.

Example ideal_rewrite (A : OrderIdeal@{u e r m} P)
    (y : P) (E : x ≈S y)
  : A x → A y.
Proof. rewrite E. exact (λ h, h). Qed.

(** Dualization keeps the generator as the chosen upper bound. *)

Example principal_ideal_bound (a b : P) (p : a ≤ x) (q : b ≤ x)
  : (ideal_bound (PrincipalIdeal x) a b p q).1 = x
  := eq_refl.

End UpperSets.

(** A large index universe must survive the restriction to
    Boolean joins. Dual generators may also use small comparisons. *)

Section FrameLevels.
Universes u e r m.
Constraint Set < u, u < e, e < r, r < m.
Context (P : Preorder@{u e r}) (B : Frame@{u e r m}).

Example finite_frame_view
  : BoundedDistributiveLattice@{u e r}
  := FrameToBoundedDistributiveLattice B.

Let D : Frame@{_ _ _ m} := LowerSetFrame P.

Example principal_cover (A : D)
  : A ≈S ajoin (S := D) (λ a : (∃ x : P, A x), PrincipalLower a.1)
  := lower_principal_join (P := P) A.

End FrameLevels.
