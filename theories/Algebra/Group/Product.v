From Cats Require Export
  Algebra.Group.Preadditive
  Algebra.Group.Zero
  Cat.Additive.
From Cats.Set.Category Require Import
  Core
  Product.

#[local]
Open Scope additive_scope.

(** * Binary Products of Abelian Groups

    Use the product setoid with componentwise addition and
    inverses. Its projections and pairings are homomorphisms. *)

(** * 阿贝尔群的二元积

    在乘积广集上逐分量定义加法和逆元。
    原有的投影与配对都是群同态。 *)

#[program]
Definition ProdAbGroup (A B : AbGroup)
  : AbGroup
  := MakeAbGroup (A ×S B)
    {|bop x y := (fst x + fst y, snd x + snd y)
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := (0, 0)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    {|inv x := (- fst x, - snd x)
    ; isInv :=
      {|inv_l := _
      ; inv_r := _
      |}
    |}
    {|comm := _|}.
Next Obligation.
  intros [x y] [x' y'] [E H] [u v] [u' v'] [F K].
  split; apply bop_proper; assumption.
Qed.
Next Obligation. split; apply assoc. Qed.
Next Obligation. destruct x. split; apply unit_l. Qed.
Next Obligation. destruct x. split; apply unit_r. Qed.
Next Obligation. split; apply inv_l. Qed.
Next Obligation. split; apply inv_r. Qed.
Next Obligation. split; apply comm. Qed.

(** Pair homomorphisms on the underlying setoids. The uniqueness
    equation is the one for the setoid product. *)

(** 在底层广集上配对同态，唯一性直接由广集积给出。 *)

#[global, program]
Instance AbGroupCat_HasProduct
  : HasProduct AbGroupCat
  :=
  {|Prod := ProdAbGroup
  ; π1 A B := _
  ; π2 A B := _
  |}.
Next Obligation.
  refine (MakeMonoidMap (@π1 SetCat SetCat_HasProduct A B)
    {|map_bop := _|} {|map_unit := _|}); intros; reflexivity.
Defined.
Next Obligation.
  refine (MakeMonoidMap (@π2 SetCat SetCat_HasProduct A B)
    {|map_bop := _|} {|map_unit := _|}); intros; reflexivity.
Defined.
Next Obligation.
  intros U f g.
  unshelve eexists.
  - refine (MakeMonoidMap (@pair SetCat SetCat_HasProduct X Y U f g)
      {|map_bop := _|} {|map_unit := _|}).
    + intros x y. split; apply map_bop.
    + split; apply map_unit.
  - split.
    + split; intro x; reflexivity.
    + intros k E.
      exact (that (@product_pair_unique SetCat _ X Y U f g) k E).
Defined.

(** The trivial group is a zero object. Binary products therefore
    give the standard additive category and its direct sums. *)

(** 平凡群是零对象。结合二元积得到阿贝尔群的加性范畴及直和。 *)

Definition AbGroupAdditiveCat
  : AdditiveCat
  := AdditiveCatOfHasAdditive AbGroupCat _.

#[global]
Instance AbGroupCat_HasCoproduct
  : HasCoproduct AbGroupCat
  := Preadditive_HasCoproduct.
