From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Fibration.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Fixed
  Instance.Set.Fam.Cat
  Instance.Set.Fam.Reindex.

(** * Cartesian Lifts of Coherent Families *)

(** * 相干族的笛卡尔提升 *)

(** Factor a family morphism through the canonical reindexing over its base
    factor. *)

(** 沿其基底分解，将族态射分解经过标准重索引。 *)

Program Definition fam_reindex_factor {X : SetC} (U : FamC) (f : X →r U)
    {V : FamC} (g : FamF V U) (u : V →r X)
    (H : (f ∘r u) ≈f g)
  : FamF V U[f]
  := MakeFamF u
    {|fiber_map := (fam_map_reindex_comp_iso f u U).1
        ∘Fam U⟦symmetry H⟧Fam ∘Fam fiber_map g|}.

(** Reindexing is universal among family morphisms above a specified base
    factor. Uniqueness retains base equivalence and compares fibers by
    transport. *)

(** 重索引对给定基底分解上的族态射具有泛性质；唯一性保留基底相等，并通过运输比
    较纤维。 *)

Definition fam_reindex_cartesian {X : SetC} (U : FamC) (f : X →r U)
  : (fam_reindex U f) ⦂ Cart(FamBaseF).
Proof.
  intros V g u H. exists (fam_reindex_factor U f g u H). split.
  - split.
    + intros x. reflexivity.
    + exists H. intros x a.
      exact (transpS_inv U (symmetry (H x)) (H x) (fiber_map g x a)).
  - intros h [Hbase [p Hp]]. exists Hbase. intros x a.
    etransitivity.
    + apply (transpS_comp U (p x) (symmetry (H x))).
    + exact (func_proper _ _ (transpS U (symmetry (H x))) _ _ (Hp x a)).
Defined.

(** This chosen structure is enabled explicitly by clients. Its base-object
    identification is reflexive, and its underlying arrow is [fam_reindex]. *)

(** 此选定结构须由客户端显式启用，基底对象识别为自反，其底层箭头是
    [fam_reindex]。 *)

Program Definition FamBaseF_HasCartLift
  : HasCartLift FamBaseF
  :=
  {|CartLift U X f := U[f]
  ; cartesian_lift_base U X f := eq_refl
  ; cartesian_lift U X f := fam_reindex U f
  |}.
Next Obligation. intros x. reflexivity. Defined.
Next Obligation. apply fam_reindex_cartesian. Defined.

(** ** Reindexing Family Morphisms

    The direct construction preserves the computation on fibers. Its universal
    characterization agrees with the abstract cartesian factor. *)

(** ** 族态射的重索引

    直接构造保留纤维上的计算，其泛性质刻画与抽象笛卡尔分解一致。 *)

Definition fam_reindex_map {X : SetC} {U V : FamC} (φ : FamF U V)
    (f : X →r U)
  : FamF U[f] V[φ ∘r f]
  := fam_map_to_fam (V⟨φ, f⟩Fam ∘Fam fam_map_reindex f (fiber_map φ)).

Notation "φ '⟦' f '⟧'" := (fam_reindex_map φ f)
  (at level 1, left associativity, format "φ ⟦ f ⟧")
  : cat_scope.

(** The reindexed family morphism commutes with the canonical reindexing
    arrows. *)

(** 重索引族态射与标准重索引箭头交换。 *)

Theorem fam_reindex_map_comm {X : SetC} {U V : FamC} (φ : FamF U V)
    (f : X →r U)
  : FamFEq (fam_comp (fam_reindex V (φ ∘r f)) φ⟦f⟧)
      (fam_comp φ (fam_reindex U f)).
Proof.
  exists (λ x, reflS (x := φ (f x))). intros x a. apply transpS_id.
Qed.

(** The direct reindexed family map equals the abstract cartesian factor. *)

(** 直接构造的重索引族映射等于抽象笛卡尔分解。 *)

Theorem fam_reindex_map_factor {X : SetC} {U V : FamC} (φ : FamF U V)
    (f : X →r U)
    (H : fmap FamBaseF (fam_reindex V (φ ∘r f)) ∘ id
      ≈ fmap FamBaseF (fam_comp φ (fam_reindex U f)))
  : FamFEq φ⟦f⟧
      (cartesian_factor (fam_reindex_cartesian V (φ ∘r f))
        (fam_comp φ (fam_reindex U f)) id H).
Proof.
  apply (that (cartesian_factor_unique
    (fam_reindex_cartesian V (φ ∘r f))
    (fam_comp φ (fam_reindex U f)) id H)). split.
  - intros x. reflexivity.
  - apply fam_reindex_map_comm.
Qed.
