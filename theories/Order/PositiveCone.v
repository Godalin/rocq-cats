From Cats Require Export
  Order.Algebra.
From Cats Require Import
  Algebra.Group.Equation
  Algebra.Group.Morphism.

#[local]
Open Scope additive_scope.
#[local]
Open Scope order_scope.

(** * Positive Cones of Abelian Groups

    A positive cone includes zero. It is closed under addition
    and meets its negative only at zero. Membership may carry
    data and must respect the equality of the group. *)

(** * 阿贝尔群的正锥

    正锥含零，对加法封闭，与自身的负锥仅交于零。
    隶属见证可以携带数据，隶属关系须保持群的指定相等。 *)

Minks.Mixin IsPositiveCone (G : AbGroup) (P : G → Type)
  :=
  { cone_proper :: Proper ([≈S] ==> iffT) P
  ; cone_zero : P 0
  ; cone_add (x y : G) : P x → P y → P (x + y)
  ; cone_pointed (x : G) : P x → P (- x) → x ≈S 0
  }.

Minks.Struct PositiveCone@{u p l r +} (G : AbGroup@{u p l})
  over  coneMember : (G → Type@{r})
  with  isPositiveCone : IsPositiveCone [G, coneMember].

(** ** From an Order to a Cone

    The nonnegative elements form a cone. Antisymmetry gives
    pointedness after translating the second inequality. *)

(** ** 从序到正锥

    非负元构成正锥。平移第二个不等式后，由反对称性可知
    一个元素和它的相反数同时非负时只能为零。 *)

Section Nonnegative.
Context (G : OrderedAbGroup).

Definition nonnegative (x : G)
  := 0 ≤ x.

#[global]
Instance nonnegative_IsPositiveCone
  : IsPositiveCone G nonnegative.
Proof.
  constructor; unfold nonnegative.
  - intros x y E. rewrite E. reflexivity.
  - reflexivity.
  - intros x y h k. transitivity (0 + 0 : G).
    + apply leq_of_equiv. symmetry. apply unit_l.
    + apply bop_monotone; assumption.
  - intros x h k. apply leq_antisym.
    + apply (snd (leq_iff_unit_leq x 0)).
      rewrite unit_r. exact k.
    + exact h.
Defined.

Definition ConeOfOrder
  : PositiveCone G
  := MakePositiveCone G nonnegative _.

End Nonnegative.

(** ** From a Cone to an Order

    Compare [x] and [y] by membership of [- x + y]. Adding
    successive differences gives transitivity. Pointedness
    gives antisymmetry without deciding membership. *)

(** ** 从正锥到序

    以差 [- x + y] 是否属于正锥来比较 [x] 和 [y]。
    将相邻的差相加得到传递性。由正锥与负锥仅交于零
    得到反对称性，无须判定隶属关系。 *)

Section ConeOrder.
Context {G : AbGroup} (P : PositiveCone G).

Definition cone_leq (x y : G)
  := P (- x + y).

(** Apply the cone's transport directly so that a computational
    membership witness can reduce independently of the equation. *)

(** 直接用正锥的搬运函数，使隶属见证中的数据可独立于等式归约。 *)

Local Definition cone_transport {x y : G} (E : x ≈S y) (h : P x)
  : P y
  := fst (cone_proper (P := P) x y E) h.

#[local]
Instance ConeOrder
  : HasOrder G
  := {|leq := cone_leq|}.

#[local]
Instance ConeOrder_IsPreorder
  : IsPreorder G.
Proof.
  constructor.
  - intros x y E. change (P (- x + y)).
    refine (cone_transport _ cone_zero).
    symmetry. rewrite E. apply inv_l.
  - intros x y z h k. change (P (- x + z)).
    refine (cone_transport _
      (cone_add (- x + y) (- y + z) h k)).
    rewrite (assoc (- x) y (- y + z)), (bop_l_solution y z).
    reflexivity.
Defined.

#[local]
Instance ConeOrder_IsPoset
  : IsPoset G.
Proof.
  constructor. intros x y h k.
  assert (E : - x + y ≈S 0).
  { apply (cone_pointed (P := P)); [exact h |].
    rewrite (inv_bop (- x) y), inv_inv. exact k. }
  rewrite <- (bop_l_solution x y), E, unit_r. reflexivity.
Qed.

#[local]
Instance ConeOrder_IsMonotoneMagma
  : IsMonotoneMagma G.
Proof.
  constructor. intros x x' y y' h k.
  change (P (- (x + y) + (x' + y'))).
  refine (cone_transport _ (cone_add (- x + x') (- y + y') h k)).
  symmetry. rewrite (inv_bop_comm x y).
  apply interchange.
Defined.

Definition OrderedAbGroupOfCone
  : OrderedAbGroup
  := OrderedAbGroupOfAbGroup G ConeOrder _ _ _.

End ConeOrder.

(** ** Recovering the Two Presentations

    Both constructions keep the original abelian group. Compare
    orders and predicates pointwise by maps in both directions,
    without identifying their witnesses. *)

(** ** 恢复两种表示

    两个构造都保留原来的阿贝尔群。逐点给出两个方向的映射
    来比较序和谓词，无须等同它们的见证。 *)

Definition order_cone_roundtrip (G : OrderedAbGroup) (x y : G)
  : x ≤[OrderedAbGroupOfCone (ConeOfOrder G)] y ↔ x ≤ y.
Proof. symmetry. exact (leq_iff_unit_leq x y). Defined.

Definition cone_order_roundtrip {G : AbGroup}
    (P : PositiveCone G) (x : G)
  : ConeOfOrder (OrderedAbGroupOfCone P) x ↔ P x.
Proof.
  change (P (- 0 + x) ↔ P x).
  apply (cone_proper (P := P)).
  rewrite (inv_unit (G := G)), unit_l. reflexivity.
Defined.

(** An additive map preserves all comparisons precisely when it
    preserves nonnegativity. Translate the source comparison to
    zero and use preservation of differences. *)

(** 加法同态保持所有比较当且仅当它保持非负性。
    将源端的比较平移到零处，再利用同态保持差即可。 *)

Definition monotone_iff_nonnegative {G H : OrderedAbGroup}
    (f : MonoidMap G H)
  : is_monotone G H f
    ↔ (∀ x : G, nonnegative G x → nonnegative H (f x)).
Proof.
  unfold nonnegative. split.
  - intros L x h. transitivity (f 0).
    + apply leq_of_equiv. symmetry. apply map_unit.
    + exact (L 0 x h).
  - intros L x y h. apply (snd (leq_iff_unit_leq _ _)).
    rewrite <- (group_map_inv f x), <- (map_bop (f := f)).
    apply L. exact (fst (leq_iff_unit_leq x y) h).
Defined.

(** For two specified cones the same criterion uses their original
    membership witnesses, even when both live on the same group. *)

(** 对给定的两个正锥，同一判据可直接使用原隶属见证，
    即使两者定义在同一个群上也成立。 *)

Definition monotone_iff_cone_map {G H : AbGroup}
    (P : PositiveCone G) (Q : PositiveCone H) (f : MonoidMap G H)
  : is_monotone (OrderedAbGroupOfCone P) (OrderedAbGroupOfCone Q) f
    ↔ (∀ x : G, P x → Q (f x)).
Proof.
  rewrite (monotone_iff_nonnegative
    (G := OrderedAbGroupOfCone P) (H := OrderedAbGroupOfCone Q) f).
  split; intros L x h.
  - apply (fst (cone_order_roundtrip Q (f x))).
    apply L. exact (snd (cone_order_roundtrip P x) h).
  - apply (snd (cone_order_roundtrip Q (f x))).
    apply L. exact (fst (cone_order_roundtrip P x) h).
Defined.
