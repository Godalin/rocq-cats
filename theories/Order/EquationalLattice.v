From Cats Require Export
  Order.Semilattice.
From Cats Require Import
  Cat.CatCat
  Cat.Induced
  Cat.Restricted.

#[local]
Open Scope order_scope.

(** * Lattices by Equations

    Two semilattices on one setoid need not induce the same
    order. Absorption relates their operations without adding
    an order or choosing any new data. *)

(** * 等式格

    同一广集上的两个半格未必诱导相同的序。吸收律把两个运算
    联系起来，无须另选序或其他数据。 *)

Section AbsorptionLaws.
Context (S : SetC) (J M : HasMagma S).
Let sup := @bop S J.
Let inf := @bop S M.

Minks.Mixin IsAbsorptive
  :=
  { sup_inf (x y : S) : sup x (inf x y) ≈S x
  ; inf_sup (x y : S) : inf x (sup x y) ≈S x
  }.

End AbsorptionLaws.

(** Both copies share [baseSet]. Distinct keys select the
    three laws for each operation. *)

(** 两份半格共享 [baseSet]，各由不同的键选取对应的三条运算律。 *)

Minks.Struct EquationalLattice
  with  Algebra.Magma.Core.baseSet,
        [hasSup, isSupAssoc, isSupComm, isSupIdem]
        : HasSemilattice [baseSet],
        [hasInf, isInfAssoc, isInfComm, isInfIdem]
        : HasSemilattice [baseSet],
        isAbsorptive : IsAbsorptive [baseSet, hasSup, hasInf].

(** ** Comparing the Two Orders

    Only commutativity and absorption are needed to pass
    between the two equations for [x ≤ y]. *)

(** ** 比较两个序

    表达 [x ≤ y] 的两个等式之间只需交换律与吸收律即可互推。 *)

Section Comparison.
Context {S : SetC} {J M : HasMagma S}
  `{!@IsCommMagma S J} `{!@IsCommMagma S M}
  `{!IsAbsorptive S J M}.
Let sup := @bop S J.
Let inf := @bop S M.

Definition absorption_orders (x y : S)
  : sup x y ≈S y ↔ inf y x ≈S x.
Proof.
  unfold sup, inf. split; intro E.
  - rewrite (@comm S M _ y x).
    transitivity (inf x (sup x y)).
    + apply bop_proper; [reflexivity | symmetry; exact E].
    + exact (inf_sup S J M x y).
  - rewrite (@comm S J _ x y).
    transitivity (sup y (inf y x)).
    + apply bop_proper; [reflexivity | symmetry; exact E].
    + exact (sup_inf S J M y x).
Defined.

End Comparison.

(** ** From Equations to Bounds

    Use the join order and transfer the universal property
    of meet along the equivalence of comparisons. Both
    operations remain the ones stored in [L]. *)

(** ** 从等式到界

    采用并诱导的序，沿比较关系的等价搬运交的泛性质。
    两个运算仍为 [L] 中原先选定的运算。 *)

Section OrderedPresentation.
Context (L : EquationalLattice).

Definition SupSemilattice
  : Semilattice
  := MakeSemilattice L (EquationalLattice_hasSup L) _ _ _.

Definition InfSemilattice
  : Semilattice
  := MakeSemilattice L (EquationalLattice_hasInf L) _ _ _.

Universe r.
Let P : JoinSemilattice@{_ _ r} := JoinOfSemilattice SupSemilattice.
Let Q : MeetSemilattice@{_ _ r} := MeetOfSemilattice InfSemilattice.

(** Give the two directions separately so that comparison
    witnesses may live in a larger universe than equality. *)

(** 分别给出两个方向，使比较见证的宇宙可以高于相等见证的宇宙。 *)

Definition lattice_orders_iff (x y : L)
  : @leq P _ x y ↔ @leq Q _ x y
  := let H := absorption_orders (J := EquationalLattice_hasSup L)
       (M := EquationalLattice_hasInf L) x y in
     (fst H, snd H).

Definition LatticeOfEquations
  : Lattice.
Proof.
  refine (LatticeOfJoinSemilattice P
    {|meet := @meet Q _ _; meet_universal := _|}).
  intros x y. split.
  - split; apply (snd (lattice_orders_iff _ _)).
    + exact (@meet_leq_l Q _ _ x y).
    + exact (@meet_leq_r Q _ _ x y).
  - intros z h k. apply (snd (lattice_orders_iff _ _)).
    exact (@leq_meet Q _ _ x y z
      (fst (lattice_orders_iff z x) h)
      (fst (lattice_orders_iff z y) k)).
Defined.

End OrderedPresentation.

(** ** From Bounds to Equations

    Project the laws from the two semilattices separately.
    The order supplies both absorption equations. *)

(** ** 从界到等式

    从两个半格分别取出各自的运算律。原来的序给出两条吸收律。 *)

Section AlgebraicPresentation.
Context (P : Lattice).
Let J := SemilatticeOfJoin P.
Let M := SemilatticeOfMeet P.

Let absorption
  : IsAbsorptive P (Semilattice_hasMagma J) (Semilattice_hasMagma M).
Proof.
  constructor.
  - exact join_meet_absorb.
  - exact meet_join_absorb.
Qed.

Definition EquationsOfLattice
  : EquationalLattice
  := MakeEquationalLattice P
    (Semilattice_hasMagma J) _ _ _
    (Semilattice_hasMagma M) _ _ _ absorption.

(** The comparison witnesses can change. Each direction is
    given by the universal property of the original join. *)

(** 比较见证可以改变。原来并的泛性质给出两个方向的转换。 *)

Definition lattice_order_roundtrip (x y : P)
  : x ≤ y ↔ @leq (LatticeOfEquations EquationsOfLattice) _ x y
  := leq_iff_join P x y.

End AlgebraicPresentation.

(** ** Lattice Homomorphisms

    The same map must preserve both operations. Its first
    magma map preserves join, and the second law preserves meet. *)

(** ** 格同态

    同一映射必须保持两个运算。原群同态给出保并律，
    另一个保持条件要求保交。 *)

Section LatticeMaps.
Context (A B : EquationalLattice).
Let meetA : Magma := InfSemilattice A.
Let meetB : Magma := InfSemilattice B.

Minks.Struct LatticeMap
  extends MagmaMap (SupSemilattice A) (SupSemilattice B)
  with  preservesInf : IsMagmaMap [meetA, meetB, underlyingMap].

End LatticeMaps.

Arguments MakeLatticeMap {_ _} & _ _ _.
Arguments LatticeMap_preservesInf {_ _} _.

(** The underlying magma maps select join. Compose the
    two meet witnesses on the same underlying functions. *)

(** 底层原群同态选取并。在同一对底层函数上复合保交见证。 *)

#[global]
Instance meet_comp_IsMagmaMap {A B C : EquationalLattice}
    (g : LatticeMap B C) (f : LatticeMap A B)
  : IsMagmaMap (InfSemilattice A) (InfSemilattice C) (g ∘r f)
  := comp_resp_IsMagmaMap
    (LatticeMap_preservesInf g) (LatticeMap_preservesInf f).

(** Equality of lattice maps is pointwise equality. *)

(** 格同态的相等就是逐点相等。 *)

#[program]
Definition LatticeRestriction
  : HomRestriction SemilatticeCat EquationalLattice SupSemilattice
  :=
  {|arrow := LatticeMap
  ; underlying := LatticeMapToMagmaMap
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition EquationalLatticeCat
  : Cat
  := RestrictedCat LatticeRestriction.

Definition LatticeCat
  : Cat
  := @InducedCat EquationalLatticeCat Lattice EquationsOfLattice.

Definition LatticeAlgebraF
  : Fct LatticeCat EquationalLatticeCat
  := InducedInclusionF Lattice EquationsOfLattice.

(** Restrict a lattice homomorphism to either operation.
    Preservation of join already implies monotonicity. *)

(** 将格同态限制到任一运算。仅保并就已蕴含单调性。 *)

Section OrderedMaps.
Context {P Q : Lattice} (f : Hom[LatticeCat] P Q).

Definition lattice_join_map
  : Hom[JoinSemilatticeCat] P Q
  := LatticeMapToMagmaMap _ _ f.

Definition lattice_meet_map
  : Hom[MeetSemilatticeCat] P Q
  := MakeMagmaMap f (LatticeMap_preservesInf f).

Lemma lattice_map_monotone
  : is_monotone P Q f.
Proof. exact (join_map_monotone lattice_join_map). Qed.

End OrderedMaps.

(** ** Equivalence of Lattice Presentations

    Recovering the order and then the equations preserves
    both operations by computation. The identity in each
    direction therefore preserves both operations. *)

(** ** 格的两种表示的等价

    从等式恢复序再取回等式时，两个运算按计算保持不变。
    因而两个方向的恒等映射都保持这两个运算。 *)

Section LatticeRecovery.
Universe r.
Let recover
  : EquationalLattice → Lattice@{_ _ r}
  := LatticeOfEquations.

Definition lattice_roundtrip_iso (A : EquationalLattice)
  : EquationsOfLattice (recover A) ≅[EquationalLatticeCat] A.
Proof.
  pose (B := EquationsOfLattice (recover A)).
  unshelve refine (@MakeLatticeMap B A id_resp _ _;
    (@MakeLatticeMap A B id_resp _ _; _)).
  1-4: constructor; intros x y; reflexivity.
  split; intro x; reflexivity.
Defined.

(** The equivalence acts by the original functions on both
    sides. Its unit and counit use the chosen representatives. *)

(** 等价在两侧沿用原函数，单位与余单位由选定代表给出。 *)

Definition LatticeOrderF
  : Fct EquationalLatticeCat LatticeCat
  := InducedRepresentativesF Lattice EquationsOfLattice
    recover lattice_roundtrip_iso.

Definition lattice_equiv
  : LatticeCat ≃C EquationalLatticeCat
  := (LatticeAlgebraF; (LatticeOrderF;
      (induced_unit_nat_iso _ _ _ lattice_roundtrip_iso,
       induced_counit_nat_iso _ _ _ lattice_roundtrip_iso))).

End LatticeRecovery.
