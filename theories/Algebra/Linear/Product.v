From Cats Require Export
  Algebra.Linear.Additive
  Algebra.Linear.Zero
  Algebra.Ring.Preadditive
  Cat.Additive.
From Cats.Set.Category Require Import
  Core
  Product.

#[local]
Open Scope additive_scope.
#[local]
Open Scope linear_scope.

(** * Products of Modules

    Addition and scalar multiplication act componentwise. The
    underlying setoid is the product with its chosen equality. *)

(** * 模的积

    加法和数乘逐分量作用。底层广集采用已有的乘积及其选定相等。 *)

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

(** ** Linear Pairing

    The setoid projections and pairing are linear. Uniqueness can
    therefore be read directly from the underlying product. *)

(** ** 线性配对

    广集的投影和配对都是线性的，唯一性直接由底层积给出。 *)

Section ModuleProducts.
Context {R : Ring}.

#[program]
Definition ProdModule (V W : LModule R)
  : LModule R
  := MakeLModule R (ProdAbGroup V W)
    {|scale a x := (a • fst x, a • snd x)
    ; scale_proper := _
    ; scale_one := _
    ; scale_mul := _
    ; scale_add := _
    ; scale_sum := _
    |}.
Next Obligation.
  intros a b E [x y] [u v] [H K]. split; apply scale_proper; assumption.
Qed.
Next Obligation. destruct x. split; apply scale_one. Qed.
Next Obligation. split; apply scale_mul. Qed.
Next Obligation. split; apply scale_add. Qed.
Next Obligation. split; apply scale_sum. Qed.

(** Use the componentwise product by default in [ModuleCat R]. *)

(** 在 [ModuleCat R] 中默认使用逐分量的积。 *)

#[global, program]
Instance ModuleCat_HasProduct
  : HasProduct (ModuleCat R)
  :=
  {|Prod := ProdModule
  ; π1 V W := _
  ; π2 V W := _
  |}.
Next Obligation.
  refine (MakeLinearMap (@π1 SetCat SetCat_HasProduct V W)
    {|map_bop := _|} {|map_scale := _|}); intros; reflexivity.
Defined.
Next Obligation.
  refine (MakeLinearMap (@π2 SetCat SetCat_HasProduct V W)
    {|map_bop := _|} {|map_scale := _|}); intros; reflexivity.
Defined.
Next Obligation.
  intros U f g.
  unshelve eexists.
  - refine (MakeLinearMap
      (@pair SetCat SetCat_HasProduct X Y U f g) _ _).
    + constructor. intros x y. split.
      * exact (linear_map_add f x y).
      * exact (linear_map_add g x y).
    + constructor. intros a x. split; apply map_scale.
  - split.
    + split; intro x; reflexivity.
    + intros k E.
      exact (that (@product_pair_unique SetCat _ X Y U f g) k E).
Defined.

End ModuleProducts.

(** The zero module and componentwise products make the
    category of left modules additive over any ring. *)

(** 对任意环，零模和逐分量积使左模范畴成为加性范畴。 *)

Definition ModuleAdditiveCat (R : Ring)
  : AdditiveCat
  := AdditiveCatOfHasAdditive (ModuleCat R) _.

#[global]
Instance ModuleCat_HasCoproduct (R : Ring)
  : HasCoproduct (ModuleCat R)
  := Preadditive_HasCoproduct.

#[local]
Open Scope ring_scope.

(** ** A Noncommutative Endomorphism Ring

    On the plane over any field, duplicate either coordinate.
    Evaluating both composites at [(1, 0)] distinguishes their
    order even when the field has only two elements. *)

(** ** 非交换的自同态环

    在任意域上的平面中，分别复制第一或第二坐标。
    在 [(1, 0)] 处求值即可区分两种复合次序，即使域只有两个元素。 *)

Section Plane.
Context (K : Field).

Definition Plane
  : VectorSpace K
  := ProdModule (SelfSpace K) (SelfSpace K).

Definition PlaneEndRing
  : Ring
  := EndRing (ModuleCat K) Plane.

Definition copy_fst
  : PlaneEndRing
  := ⟨π1[SelfSpace K,SelfSpace K],π1⟩.

Definition copy_snd
  : PlaneEndRing
  := ⟨π2[SelfSpace K,SelfSpace K],π2⟩.

Lemma plane_noncomm
  : ¬ (copy_fst ⋅ copy_snd ≈S copy_snd ⋅ copy_fst).
Proof.
  intro H. apply (@one_ne_zero K).
  symmetry. exact (fst (H (1, 0))).
Qed.

End Plane.
