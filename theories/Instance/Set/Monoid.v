From Cats Require Import
  Algebra.Monoid.Presentation
  Cat.Monoidal.Monoid
  Instance.Set.Magma
  Instance.Set.Core
  Instance.Set.Terminal
  Instance.Set.Product
  Cat.Monoidal.Cartesian.

Local Open Scope algebra_scope.

(** * Setoid Monoids as Cartesian Monoid Objects

    With the standard setoid product as tensor, the internal and
    external descriptions of monoids give equivalent categories. *)

(** * 作为笛卡尔幺半群对象的广集幺半群

    以标准广集积为张量，幺半群的内部描述和外部描述给出等价的范畴。 *)

Definition SetCart_HasMonoidal
  : HasMonoidal SetCat
  := CartCat_HasMonoidal.

(** ** Setoid Monoids as Monoid Objects

    Realize a complete monoid [M] as a monoid object using the
    standard terminal setoid and products. *)

(** ** 广集幺半群作为幺半群对象

    用广集的标准终对象和积，将完整幺半群 [M] 实现为笛卡尔幺半群对象。 *)

Section SetMonoid.
Context (M : Monoid).

(** The unit element gives a respectful map from the singleton set. *)

(** 单位元素给出从单元素集合出发的保相等映射。 *)

Program Definition set_monoid_unit_resp
  : UnitS →r M
  :=
  MakeFunS_resp {|resp_func _ := 1
  |}.
Next Obligation. intros x y H. reflexivity. Qed.

(** The existing algebra laws verify the internal diagrams. *)

(** 已有代数定律验证内部交换图表。 *)

Program Definition SetMonoidObj
  : MonoidObj SetCat
  := MakeMonoidObj M
    {|monoid_obj_unit := set_monoid_unit_resp
    ; monoid_obj_mul := set_magma_mul_resp M
    ; isMonoidObj :=
        {|monoid_obj_unit_l := _
        ; monoid_obj_unit_r := _
        ; monoid_obj_assoc := _
        |}
    |}.
Next Obligation. intros [u x]. exact (mul_unit_l x). Qed.
Next Obligation. intros [x u]. exact (mul_unit_r x). Qed.
Next Obligation. intros [[x y] z]. exact (mul_assoc x y z). Qed.

End SetMonoid.

Local Open Scope monoidal_scope.

(** ** Reading an Internal Monoid

    Evaluate the unit at the singleton and multiplication at a pair.
    Respectfulness follows from the stored arrow. The diagrams give
    precisely the two unit laws and associativity in the carrier setoid. *)

(** ** 读出内部幺半群

    在单点处取单位，在序对处取乘积。保相等性来自已保存的态射，
    交换图表恰好给出载体广集上的两条单位律及结合律。 *)

Section External.
Context (A : MonoidObj SetCat).

Program Definition SetObjMagma : Magma
  := MakeMagma (A : SetCat)
    {|mul x y := m[A] (x,y)
    ; mul_proper := _
    |}.
Next Obligation.
  intros x x' E y y' H.
  apply (@func_proper _ _ m[A]). now split.
Qed.

Program Definition SetObjSemigroup : Semigroup
  := SemigroupOfMagma SetObjMagma {|mul_assoc := _|}.
Next Obligation.
  exact (monoid_obj_assoc (isMonoidObj A) ((x,y),z)).
Qed.

Program Definition SetObjMonoid : Monoid
  := MonoidOfSemigroup SetObjSemigroup
    {|mul_unit := e[A] tt
    ; isUnit :=
      {|mul_unit_l := _
      ; mul_unit_r := _
      |}
    |}.
Next Obligation. exact (monoid_obj_unit_l (isMonoidObj A) (tt,x)). Qed.
Next Obligation. exact (monoid_obj_unit_r (isMonoidObj A) (x,tt)). Qed.

End External.

(** ** The Same Homomorphisms

    The maps remain unchanged. Evaluate the diagrams on the singleton
    and on pairs, and reconstruct them by eliminating those inputs. *)

(** ** 同一组同态

    保留原映射。在单点和序对上计算图表，再通过消去这些输入恢复图表。 *)

Lemma set_obj_monoid_hom (A B : MonoidObj SetCat)
    (f : Hom[SetCat] A B)
  : is_monoid_hom A B f ↔
    IsMonoidMap (SetObjMonoid A) (SetObjMonoid B) f.
Proof.
  split.
  - intros [Hu Hm]. constructor; constructor.
    + intros x y. exact (Hm (x,y)).
    + exact (Hu tt).
  - intros [[Hm] [Hu]]. split.
    + intros []. exact Hu.
    + intros [x y]. exact (Hm x y).
Qed.

Lemma set_monoid_obj_hom (M N : Monoid) (f : M →r N)
  : IsMonoidMap M N f ↔
    is_monoid_hom (SetMonoidObj M) (SetMonoidObj N) f.
Proof.
  split.
  - intros [[Hm] [Hu]]. split.
    + intros []. exact Hu.
    + intros [x y]. exact (Hm x y).
  - intros [Hu Hm]. constructor; constructor.
    + intros x y. exact (Hm (x,y)).
    + exact (Hu tt).
Qed.

(** Package each direction as a functor with identity action on the
    underlying respectful maps. *)

(** 两个方向均打包为函子，对底层保相等映射的作用都是恒等。 *)

Program Definition SetMonoidObjF : Fct MonoidCat (MonoidObjCat SetCat)
  := MakeFct
    {|fobj := SetMonoidObj
    ; fmap M N f :=
        (f; fst (set_monoid_obj_hom M N f)
          (MonoidMapToIsMonoidMap M N f))
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Program Definition SetObjMonoidF : Fct (MonoidObjCat SetCat) MonoidCat
  := MakeFct
    {|fobj := SetObjMonoid
    ; fmap A B f := MonoidMapOfIsMonoidMap
        (SetObjMonoid A) (SetObjMonoid B) f.1
        (fst (set_obj_monoid_hom A B f.1) f.2)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** Natural Comparisons

    The two round trips act by identity functions. The internal unit
    is recovered on every singleton input and multiplication on every
    pair, without equating records or their proof fields. *)

(** ** 自然比较

    两次往返均以恒等函数作比较。内部单位在每个单点输入处恢复，
    乘法在每个序对处恢复，不要求记录或证明字段相等。 *)

Program Definition SetMonoidRoundtripN
  : SetObjMonoidF ∘F SetMonoidObjF ⇒ @IdF MonoidCat
  := MakeNat
    {|nt M := @MakeMonoidMap _ _ id_resp
        {|map_mul := _|} {|map_one := _|}|}
    {|nat_naturality := _|}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition set_monoid_roundtrip_iso
  : SetObjMonoidF ∘F SetMonoidObjF ≅N @IdF MonoidCat.
Proof.
  exists SetMonoidRoundtripN. intro M.
  unshelve eexists (@MakeMonoidMap M (SetObjMonoid (SetMonoidObj M))
    id_resp {|map_mul := _|} {|map_one := _|}).
  - intros. reflexivity.
  - reflexivity.
  - split; intro x; reflexivity.
Defined.

Definition SetObjComparison (A : MonoidObj SetCat)
  : MonoidHomS (SetMonoidObj (SetObjMonoid A)) A.
Proof.
  exists id_resp. apply (snd (set_obj_monoid_hom _ _ _)).
  constructor; constructor; intros; reflexivity.
Defined.

Definition SetObjComparisonInv (A : MonoidObj SetCat)
  : MonoidHomS A (SetMonoidObj (SetObjMonoid A)).
Proof.
  exists id_resp. apply (snd (set_obj_monoid_hom _ _ _)).
  constructor; constructor; intros; reflexivity.
Defined.

Program Definition SetObjRoundtripN
  : SetMonoidObjF ∘F SetObjMonoidF ⇒ @IdF (MonoidObjCat SetCat)
  := MakeNat {|nt := SetObjComparison|} {|nat_naturality := _|}.
Next Obligation. intro x. reflexivity. Qed.

Definition set_obj_roundtrip_iso
  : SetMonoidObjF ∘F SetObjMonoidF ≅N @IdF (MonoidObjCat SetCat).
Proof.
  exists SetObjRoundtripN. intro A.
  exists (SetObjComparisonInv A). split; intro x; reflexivity.
Defined.

(** Setoid monoids and cartesian monoid objects are equivalent. *)

(** 广集幺半群与笛卡尔幺半群对象组成的范畴等价。 *)

Definition set_monoid_equiv : MonoidCat ≃C MonoidObjCat SetCat
  := (SetMonoidObjF; (SetObjMonoidF;
       (set_monoid_roundtrip_iso, set_obj_roundtrip_iso))).

(** Both triangle comparisons are pointwise identities. *)

(** 两个三角比较逐点都是恒等映射。 *)

Lemma set_monoid_triangle (M : Monoid)
  : fmap SetMonoidObjF (set_monoid_roundtrip_iso.1 M)
    ≈ set_obj_roundtrip_iso.1 (SetMonoidObjF M).
Proof. intro x. reflexivity. Qed.

Lemma set_obj_triangle (A : MonoidObj SetCat)
  : fmap SetObjMonoidF (set_obj_roundtrip_iso.1 A)
    ≈ set_monoid_roundtrip_iso.1 (SetObjMonoidF A).
Proof. intro x. reflexivity. Qed.

(** Pass through the setoid monoid on the same carrier. *)

(** 经由同一载体上的广集幺半群得到两种范畴呈现的等价。 *)

Definition monoid_obj_one_obj_equiv : MonoidObjCat SetCat ≃C OneObjCat
  := iso_trans (iso_symm set_monoid_equiv) monoid_one_obj_equiv.
