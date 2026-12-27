From Cats.Topology Require Export Category Upper.
From Cats Require Export
  Order.Category
  Cat.FreeObject.Adjunction.

#[local]
Open Scope order_scope.

(** * The Specialization Preorder

    Take [x ≤ y] to mean that every open containing [x] also
    contains [y]. Keep the original equality of points even when
    opens cannot distinguish them. *)

(** * 特化预序

    若每个包含 [x] 的开集也包含 [y]，则记 [x ≤ y]。
    即使开集无法区分两点，也保留原来的点相等。 *)

Definition specializes {X : TopSpace} (x y : X)
  := ∀ U, is_open X U → U x → U y.

Definition Specialization (X : TopSpace)
  : Preorder.
Proof.
  refine (MakePreorder X {|leq := specializes|}
    {|leq_of_equiv := _; leq_trans := _|}).
  - intros x y E U h. exact (open_transport h E).
  - intros x y z p q U h u. exact (q U h (p U h u)).
Defined.

(** Every open is upper for the specialization preorder. *)

(** 每个开集在特化预序下都是上闭集。 *)

Definition open_upper {X : TopSpace} {U : X → Type}
    (h : is_open X U)
  : IsUpper (Specialization X) U.
Proof. constructor. intros x y p. exact (p U h). Defined.

(** Pull an open back before using the comparison in the source. *)

(** 先取开集的原像，再使用源空间中的比较。 *)

Definition specialization_monotone {X Y : TopSpace}
    (f : ContMap X Y)
  : is_monotone (Specialization X) (Specialization Y) f.
Proof.
  intros x y p U h. exact (p _ (open_preimage (f := f) h)).
Defined.

#[program]
Definition SpecF
  : Fct TopCat PreorderCat
  := MakeFct
    {|fobj := Specialization
    ; fmap _ _ f := (f; specialization_monotone f)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** Alexandrov Spaces

    The upper sets of a preorder are precisely its Alexandrov
    opens. The universal arrow to the specialization preorder
    acts as the identity on points. *)

(** ** Alexandrov 空间

    预序的上闭集恰为 Alexandrov 开集。
    到特化预序的泛箭头在点上是恒等映射。 *)

Definition AlexSpace@{u e r m o} (P : Preorder@{u e r})
  : TopSpace@{u e m o}
  := MakeTopSpace P (UpperTopology (@leq P _) leq_of_equiv).

Definition alex_unit (P : Preorder)
  : MonotoneMapS P (Specialization (AlexSpace P)).
Proof.
  exists id_resp. intros x y p U h. exact (h x y p).
Defined.

Definition alex_continuous {P : Preorder} {X : TopSpace}
    (f : MonotoneMapS P (Specialization X))
  : IsContinuous (AlexSpace P) X f.1.
Proof.
  constructor. intros U h x y p. exact (f.2 x y p U h).
Defined.

Definition alex_universal (P : Preorder)
  : is_universal_arrow SpecF (A := AlexSpace P) (alex_unit P).
Proof.
  intros X f. exists (MakeContMap f.1 (alex_continuous f)).
  split; [intro x; reflexivity | intros g E; exact E].
Defined.

#[global]
Instance SpecF_HasFreeObj
  : HasFreeObj SpecF
  := FreeObjOfUniversal SpecF AlexSpace alex_unit alex_universal.

Definition AlexF
  : Fct PreorderCat TopCat
  := FreeFct SpecF.

Definition AlexAdj
  : AlexF ⊣ SpecF
  := FreeAdj SpecF.

(** When comparisons fit in the membership universe, principal
    upper sets detect the original order. This argument uses
    neither resizing nor a choice of representatives. *)

(** 当比较见证能放入隶属宇宙时，主上集可检出原来的序。
    此论证无需宇宙缩小或选取代表元。 *)

Definition PrincipalUpper_open@{r m +} {P : Preorder@{_ _ r}}
    (x : P)
  : is_open (AlexSpace@{_ _ r m _} P) (PrincipalUpper x)
  := @upper_closed@{r _ _ _} P (PrincipalUpper x) _.

Lemma alex_specialization@{r m +}
    {P : Preorder@{_ _ r}} (x y : P)
  : x ≤[Specialization (AlexSpace@{_ _ r m _} P)] y ↔ x ≤ y.
Proof.
  split.
  - intro h. apply (h (PrincipalUpper x)).
    + exact (PrincipalUpper_open x).
    + exact (reflexivity x).
  - exact ((alex_unit P).2 x y).
Qed.

(** ** Indistinguishable Points

    Use the constructive [T0] condition. Equal open memberships
    imply the specified equality of points. There is no need to
    choose a distinguishing open for each pair of unequal points. *)

(** ** 不可区分的点

    使用构造性的 [T0] 条件。若两点对所有开集的隶属关系相同，
    则两点在指定相等下相等。无需为每对不相等的点选取区分开集。 *)

Definition is_t0 (X : TopSpace)
  := ∀ x y : X, (∀ U, is_open X U → (U x ↔ U y)) → x ≈S y.

Lemma t0_iff_antisym (X : TopSpace)
  : is_t0 X ↔ IsPoset (Specialization X).
Proof.
  split.
  - intro H. constructor. intros x y p q. apply H.
    intros U h. split; [exact (p U h) | exact (q U h)].
  - intros H x y E. apply (leq_antisym (S := Specialization X)).
    + intros U h. exact (fst (E U h)).
    + intros U h. exact (snd (E U h)).
Qed.

(** Principal upper sets distinguish the points of a poset. *)

(** 主上集区分偏序中的点。 *)

Lemma alex_t0@{r m +} (P : Poset@{_ _ r})
  : is_t0 (AlexSpace@{_ _ r m _} P).
Proof.
  apply (snd (t0_iff_antisym _)).
  constructor. intros x y p q. apply (leq_antisym (S := P)).
  - exact (fst (alex_specialization (P := P) x y) p).
  - exact (fst (alex_specialization (P := P) y x) q).
Qed.
