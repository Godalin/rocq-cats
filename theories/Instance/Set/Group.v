From Cats Require Export
  Algebra.Group.Presentation
  Cat.Monoidal.Group
  Instance.Set.Monoid.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Terminal
  Instance.Set.Product.

Local Open Scope monoidal_scope.
Local Open Scope algebra_scope.

(** * Three Presentations of Groups

    The cartesian monoid comparison already transports multiplication
    and unit. The remaining datum is the inverse. Its respectfulness
    follows from inverse uniqueness in the original group. *)

(** * 群的三种呈现

    笛卡尔幺半群比较已经运输乘法与单位元。剩下的数据是取逆运算，
    它的保相等性来自原群中逆的唯一性。 *)

Program Definition SetGroupObj (G : Group) : GroupObj SetCat
  := GroupObjOfMonoidObj (SetMonoidObj G)
    {|group_obj_inv := MakeFunS_resp {|resp_func x := (x : G)⁻¹|}
    ; isGroupObj :=
      {|group_obj_inv_l := _
      ; group_obj_inv_r := _
      |}
    |}.
Next Obligation.
  exact (@inv_proper G _ (isInv (HasInv := Group_hasInv G))).
Qed.

(** The two projections evaluate to the supplied law witnesses,
    even when the equality of the setoid has several inhabitants. *)

(** 即使广集相等有多个见证，这两个投影也计算为原来给定的定律见证。 *)

Next Obligation. intro x. exact (mul_inv_l (x : G)). Defined.
Next Obligation. intro x. exact (mul_inv_r (x : G)). Defined.

(** Evaluate the inverse diagrams at an arbitrary element. *)

(** 在任意元素处计算逆元图表。 *)

Program Definition SetObjGroup (A : GroupObj SetCat) : Group
  := GroupOfMonoid (SetObjMonoid A)
    {|inv := inv[A]
    ; isInv :=
      {|mul_inv_l := group_obj_inv_l (isGroupObj
        (GroupObj_hasGroupObj A))
      ; mul_inv_r :=
        group_obj_inv_r (isGroupObj (GroupObj_hasGroupObj A))
      |}
    |}.


(** ** Restricting the Monoid Equivalence

    Both directions retain the underlying respectful map. The
    homomorphism laws are exactly those of the monoid comparison. *)

(** ** 限制幺半群等价

    两个方向均保留底层保相等映射。同态律恰好是幺半群比较中的同态律。 *)

Program Definition SetGroupObjF : Fct GroupCat (GroupObjCat SetCat)
  := MakeFct
    {|fobj := SetGroupObj
    ; fmap G H := @fmap _ _ SetMonoidObjF G H
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Program Definition SetObjGroupF : Fct (GroupObjCat SetCat) GroupCat
  := MakeFct
    {|fobj := SetObjGroup
    ; fmap A B := @fmap _ _ SetObjMonoidF
        (GroupObjToMonoidObj A) (GroupObjToMonoidObj B)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** The same identity maps and inverses compare both round trips. *)

(** 两个往返比较沿用原来的恒等映射及其逆。 *)

Program Definition set_group_roundtrip_iso
  : SetObjGroupF ∘F SetGroupObjF ≅N @IdF GroupCat
  := (MakeNat {|nt G := set_monoid_roundtrip_iso.1 G|}
      {|nat_naturality := _|};
      λ G, set_monoid_roundtrip_iso.2 G).
Next Obligation.
  exact (nat_naturality set_monoid_roundtrip_iso.1 f).
Qed.

Program Definition set_group_obj_roundtrip_iso
  : SetGroupObjF ∘F SetObjGroupF ≅N @IdF (GroupObjCat SetCat)
  := (MakeNat {|nt A := set_obj_roundtrip_iso.1 (GroupObjToMonoidObj A)|}
      {|nat_naturality := _|};
      λ A, set_obj_roundtrip_iso.2 (GroupObjToMonoidObj A)).
Next Obligation. exact (nat_naturality set_obj_roundtrip_iso.1 f). Qed.

Definition set_group_equiv : GroupCat ≃C GroupObjCat SetCat
  := (SetGroupObjF; (SetObjGroupF;
       (set_group_roundtrip_iso, set_group_obj_roundtrip_iso))).

Lemma set_group_triangle (G : Group)
  : fmap SetGroupObjF (set_group_roundtrip_iso.1 G)
    ≈ set_group_obj_roundtrip_iso.1 (SetGroupObjF G).
Proof. exact (set_monoid_triangle G). Qed.

Lemma set_group_obj_triangle (A : GroupObj SetCat)
  : fmap SetObjGroupF (set_group_obj_roundtrip_iso.1 A)
    ≈ set_group_roundtrip_iso.1 (SetObjGroupF A).
Proof. exact (set_obj_triangle A). Qed.

(** Internal groups in setoids and strict one-object groupoids are
    equivalent through their common presentation as setoid groups. *)

(** 广集中的内部群与严格单对象群胚经由共同的广集群呈现给出等价。 *)

Definition group_obj_one_obj_equiv : GroupObjCat SetCat ≃C OneObjGpdCat
  := iso_trans (iso_symm set_group_equiv) group_one_obj_equiv.
