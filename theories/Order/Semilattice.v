From Cats Require Export
  Algebra.Semigroup.Category
  Algebra.Monoid.Morphism
  Order.Lattice.
From Cats Require Import
  Cat.CatCat
  Cat.Induced.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope order_scope.

(** * Semilattices as Algebras

    Idempotence concerns a single operation. The algebraic
    presentation of a semilattice adds it to a commutative
    semigroup, without selecting an order or a unit. *)

(** * 作为代数的半格

    幂等律只涉及一个运算。半格的代数表示在交换半群上加入幂等律，
    无须选定序或单位元。 *)

Minks.Mixin IsIdemMagma (S : SetC)
  extends HasMagma S
  :=
  { idem (x : S) : bop x x ≈S x }.

Minks.Struct Semilattice
  extends Semigroup, CommMagma
  with  isIdemMagma : IsIdemMagma
  exports HasSemilattice [baseSet].

(** ** The Order Induced by an Operation

    Read the operation as join. Its comparison witnesses
    are equality witnesses and may inhabit any universe large
    enough to contain them. *)

(** ** 运算诱导的序

    将运算读作并。比较见证就是相等见证，比较关系的宇宙
    只须足以容纳这些见证。 *)

Definition bop_leq {A : Magma} (x y : A)
  := x ⋅ y ≈S y.

Lemma bop_leq_trans {A : Semigroup} (x y z : A)
  : bop_leq x y → bop_leq y z → bop_leq x z.
Proof.
  unfold bop_leq. intros H K.
  transitivity (x ⋅ (y ⋅ z)).
  - rewrite K. reflexivity.
  - rewrite <- assoc, H. exact K.
Qed.

(** For a semilattice, idempotence supplies reflexivity
    and commutativity gives antisymmetry. *)

(** 对半格而言，幂等律给出自反性，交换律给出反对称性。 *)

Section InducedJoin.
Universes u p l r.
Context (A : Semilattice@{u p l}).

Definition BopPoset
  : Poset@{u p r}.
Proof.
  unshelve refine (MakePoset A {|leq x y := bop_leq x y|} _ _).
  - constructor.
    + intros x y H. change (x ⋅ y ≈S y). rewrite H. apply idem.
    + exact (bop_leq_trans (A := A)).
  - constructor. intros x y H K.
    transitivity (y ⋅ x); [symmetry; exact K |].
    rewrite comm. exact H.
Defined.

(** Idempotence gives the two upper bounds. Associativity
    combines comparisons with a common upper bound. *)

(** 幂等律给出两个上界条件。结合律将与同一上界的比较合并。 *)

Lemma bop_is_join (x y : A)
  : @is_join BopPoset _ x y (x ⋅ y).
Proof.
  split.
  - split.
    + change (x ⋅ (x ⋅ y) ≈S x ⋅ y).
      rewrite <- assoc, idem. reflexivity.
    + change (y ⋅ (x ⋅ y) ≈S x ⋅ y).
      rewrite comm_l, idem. reflexivity.
  - intros z h k. change ((x ⋅ y) ⋅ z ≈S z).
    rewrite assoc, (k : y ⋅ z ≈S z). exact h.
Qed.

Definition JoinOfSemilattice
  : JoinSemilattice
  := JoinSemilatticeOfPoset BopPoset
    (JoinOfUniversal (S := BopPoset) (@bop A _) bop_is_join).
End InducedJoin.

(** ** Recovering the Algebra

    Keep the chosen join of [P]. Its universal property already
    gives the three equations and recovers the original order. *)

(** ** 恢复代数

    沿用 [P] 选定的并。由其泛性质可得三条等式并恢复原来的序。 *)

Section JoinAlgebra.
Context (P : JoinSemilattice).

Let JoinMagma
  : HasMagma P
  := {|bop x y := x ⊔ y; bop_proper := join_proper|}.

Definition SemilatticeOfJoin
  : Semilattice.
Proof.
  refine (MakeSemilattice P JoinMagma _ _ _).
  - constructor. exact join_assoc.
  - constructor. exact join_comm.
  - constructor. exact join_idem.
Defined.

Definition leq_iff_join (x y : P)
  : x ≤ y ↔ x ⊔ y ≈S y.
Proof.
  split.
  - intro H. apply leq_antisym.
    + apply join_leq; [exact H | reflexivity].
    + apply leq_join_r.
  - intro E. transitivity (x ⊔ y).
    + apply leq_join_l.
    + apply leq_of_equiv. exact E.
Defined.
End JoinAlgebra.

(** ** Maps Preserving Joins

    The two induced categories use the same magma maps.
    Preserving the operation implies monotonicity. *)

(** ** 保并映射

    两个诱导范畴都沿用原群同态。保持运算蕴含单调性。 *)

Definition SemilatticeCat
  : Cat
  := @InducedCat SemigroupCat Semilattice SemilatticeToSemigroup.

Definition JoinSemilatticeCat
  : Cat
  := @InducedCat SemilatticeCat JoinSemilattice SemilatticeOfJoin.

Definition JoinAlgebraF
  : Fct JoinSemilatticeCat SemilatticeCat
  := InducedInclusionF JoinSemilattice SemilatticeOfJoin.

Lemma map_join {P Q : JoinSemilattice}
    (f : Hom[JoinSemilatticeCat] P Q) (x y : P)
  : f (x ⊔ y) ≈S f x ⊔ f y.
Proof. exact (map_bop (f := f) x y). Qed.

Lemma join_map_monotone {P Q : JoinSemilattice}
    (f : Hom[JoinSemilatticeCat] P Q)
  : is_monotone P Q f.
Proof.
  intros x y h. apply (fst (leq_iff_join P x y)) in h.
  apply (snd (leq_iff_join Q _ _)).
  transitivity (f (x ⊔ y)).
  - symmetry. exact (map_join f x y).
  - exact (func_proper f _ _ h).
Qed.

(** ** Equivalence of Presentations

    Keep the comparison universe [r] independent of the equality
    universe. Both round trips use identity functions. The proof
    of respectfulness of the recovered operation may change. *)

(** ** 两种表示的等价

    保留独立于相等宇宙的比较宇宙 [r]。两个往返都用恒等函数，
    恢复出的运算可以带有不同的保相等证明。 *)

#[local]
Definition same_operation_iso {S : SetC} (J K : HasMagma S)
    (H : ∀ x y, @bop S J x y ≈S @bop S K x y)
  : MakeMagma S J ≅[MagmaCat] MakeMagma S K.
Proof.
  pose (A := MakeMagma S J).
  pose (B := MakeMagma S K).
  unshelve refine (@MakeMagmaMap A B id_resp _;
    (@MakeMagmaMap B A id_resp _; _)).
  - constructor. exact H.
  - constructor. intros x y. symmetry. apply H.
  - split; intro x; reflexivity.
Defined.

#[local]
Arguments same_operation_iso {_} _ _ & _.

(** Interpret the semilattice operation as join, retaining
    the original setoid and the action of each map. *)

(** 将半格运算解释为并，保留原广集和各映射的作用。 *)

Section Recovery.
Universe r.
Let recover
  : Semilattice → JoinSemilattice@{_ _ r}
  := JoinOfSemilattice.

Definition semilattice_roundtrip_iso (A : Semilattice)
  : SemilatticeOfJoin (recover A) ≅[SemilatticeCat] A
  := same_operation_iso _ _ (λ x y, reflexivity _).

(** The representatives of the induced category supply both
    natural isomorphisms. *)

(** 诱导范畴的代表构造提供两个自然同构。 *)

Definition JoinOrderF
  : Fct SemilatticeCat JoinSemilatticeCat
  := InducedRepresentativesF JoinSemilattice SemilatticeOfJoin
    recover semilattice_roundtrip_iso.

Definition join_semilattice_equiv
  : JoinSemilatticeCat ≃C SemilatticeCat
  := (JoinAlgebraF; (JoinOrderF;
      (induced_unit_nat_iso _ _ _ semilattice_roundtrip_iso,
       induced_counit_nat_iso _ _ _ semilattice_roundtrip_iso))).

End Recovery.

(** ** Units and Duality

    A least element is exactly a unit for join. Reversing the
    order gives the meet presentation and its greatest element. *)

(** ** 单位元与对偶

    最小元恰为并的单位元。反转序就得到交的表示与相应的最大元。 *)

Definition bottom_iff_unit (P : JoinSemilattice) (e : P)
  : is_bottom e ↔ IsUnit (SemilatticeOfJoin P) e.
Proof.
  split.
  - intro H. constructor; intro x.
    + exact (fst (leq_iff_join P e x) (H x)).
    + transitivity (e ⊔ x).
      * apply join_comm.
      * exact (fst (leq_iff_join P e x) (H x)).
  - intros [L _] x. exact (snd (leq_iff_join P e x) (L x)).
Defined.

Definition DualJoin (P : MeetSemilattice)
  : JoinSemilattice
  := JoinSemilatticeOfPoset (DualPoset P)
    (JoinOfUniversal (S := DualPoset P) (@meet P _ _) meet_universal).

Definition DualMeet (P : JoinSemilattice)
  : MeetSemilattice
  := MeetSemilatticeOfPoset (DualPoset P) (@dualMeet P _ _).

Definition SemilatticeOfMeet (P : MeetSemilattice)
  : Semilattice
  := SemilatticeOfJoin (DualJoin P).

Definition MeetOfSemilattice@{r +} (A : Semilattice)
  : MeetSemilattice@{_ _ r}
  := DualMeet (JoinOfSemilattice A).

Definition leq_iff_meet (P : MeetSemilattice) (x y : P)
  : x ≤ y ↔ y ⊓ x ≈S x
  := leq_iff_join (DualJoin P) y x.

Definition top_iff_unit (P : MeetSemilattice) (e : P)
  : is_top e ↔ IsUnit (SemilatticeOfMeet P) e
  := bottom_iff_unit (DualJoin P) e.

(** ** Semilattices with Units

    Use bottom as the unit for join. The order dual then
    gives meet with top as its unit. A map into either monoid
    needs just the two corresponding preservation laws. *)

(** ** 有单位元的半格

    以底元为并运算的单位元。取对偶得到以顶元为单位元的交运算。
    到这两种幺半群的映射只须给出对应的两条保持律。 *)

Definition JoinMonoid (P : JoinSemilattice) `{!HasBottom P}
  : CommMonoid
  := CommMonoidOfSemigroup (SemilatticeOfJoin P)
    {|bop_unit := ⊥
    ; isUnit := fst (bottom_iff_unit P ⊥) bottom_leq
    |} _.

Definition MeetMonoid (P : MeetSemilattice) `{!HasTop P}
  : CommMonoid
  := @JoinMonoid (DualJoin P)
    (BottomOfLeast (S := DualJoin P) ⊤ leq_top).

Definition MonoidMapOfJoin {M : Monoid} (P : JoinSemilattice)
    `{!HasBottom P} (f : M →r P)
    (h : ∀ x y, f (x ⋅ y) ≈S f x ⊔ f y)
    (k : f 1 ≈S ⊥)
  : MonoidMap M (JoinMonoid P).
Proof.
  refine (MakeMonoidMap f _ _).
  - constructor. exact h.
  - constructor. exact k.
Defined.

Definition MonoidMapOfMeet {M : Monoid} (P : MeetSemilattice)
    `{!HasTop P} (f : M →r P)
    (h : ∀ x y, f (x ⋅ y) ≈S f x ⊓ f y)
    (k : f 1 ≈S ⊤)
  : MonoidMap M (MeetMonoid P)
  := @MonoidMapOfJoin M (DualJoin P)
    (BottomOfLeast (S := DualJoin P) ⊤ leq_top) f h k.

(** ** Meet-Preserving Maps

    Read a meet as join in the reverse order. Both source
    and target reverse their comparisons, so the underlying
    map is monotone for the original orders. *)

(** ** 保交映射

    将交读作反序中的并。源和目标同时反转比较，
    因此底层映射在原来的序下仍然单调。 *)

Definition MeetSemilatticeCat
  : Cat
  := @InducedCat SemilatticeCat MeetSemilattice SemilatticeOfMeet.

Definition MeetAlgebraF
  : Fct MeetSemilatticeCat SemilatticeCat
  := InducedInclusionF MeetSemilattice SemilatticeOfMeet.

Lemma map_meet {P Q : MeetSemilattice}
    (f : Hom[MeetSemilatticeCat] P Q) (x y : P)
  : f (x ⊓ y) ≈S (f x : Q) ⊓ f y.
Proof. exact (map_bop (f := f) x y). Qed.

Lemma meet_map_monotone {P Q : MeetSemilattice}
    (f : Hom[MeetSemilatticeCat] P Q)
  : is_monotone P Q f.
Proof.
  intros x y.
  exact (join_map_monotone (P := DualJoin P) (Q := DualJoin Q) f y x).
Qed.

(** The double dual preserves the chosen operation, so the
    join comparison also supplies the meet comparison. *)

(** 两次取对偶保留选定的运算，因此并的比较也给出交的比较。 *)

Section MeetRecovery.
Universe r.
Let recover
  : Semilattice → MeetSemilattice@{_ _ r}
  := MeetOfSemilattice.

Definition meet_semilattice_roundtrip_iso (A : Semilattice)
  : SemilatticeOfMeet (recover A) ≅[SemilatticeCat] A
  := same_operation_iso _ _ (λ x y, reflexivity _).

Definition MeetOrderF
  : Fct SemilatticeCat MeetSemilatticeCat
  := InducedRepresentativesF MeetSemilattice SemilatticeOfMeet
    recover meet_semilattice_roundtrip_iso.

Definition meet_semilattice_equiv
  : MeetSemilatticeCat ≃C SemilatticeCat
  := (MeetAlgebraF; (MeetOrderF;
      (induced_unit_nat_iso _ _ _ meet_semilattice_roundtrip_iso,
       induced_counit_nat_iso _ _ _ meet_semilattice_roundtrip_iso))).

End MeetRecovery.
