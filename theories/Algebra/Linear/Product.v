From Cats Require Export
  Algebra.Linear.Additive
  Algebra.Ring.Preadditive
  Cat.Product.Core.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Product.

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
    {|mul x y := (fst x + fst y, snd x + snd y)
    ; mul_proper := _
    |}
    {|mul_assoc := _|}
    {|mul_unit := (0, 0)
    ; isUnit :=
      {|mul_unit_l := _
      ; mul_unit_r := _
      |}
    |}
    {|inv x := (- fst x, - snd x)
    ; isInv :=
      {|mul_inv_l := _
      ; mul_inv_r := _
      |}
    |}
    {|mul_comm := _|}.
Next Obligation.
  intros [x y] [x' y'] [E H] [u v] [u' v'] [F K].
  split; apply mul_proper; assumption.
Qed.
Next Obligation. split; apply mul_assoc. Qed.
Next Obligation. destruct x. split; apply mul_unit_l. Qed.
Next Obligation. destruct x. split; apply mul_unit_r. Qed.
Next Obligation. split; apply mul_inv_l. Qed.
Next Obligation. split; apply mul_inv_r. Qed.
Next Obligation. split; apply mul_comm. Qed.

(** ** Linear Pairing

    The setoid projections and pairing are linear. Uniqueness can
    therefore be read directly from the underlying product. *)

(** ** 线性配对

    广集的投影和配对都是线性的，唯一性直接由底层积给出。 *)

Section ModuleProducts.
Context {R : Ring}.

#[program]
Definition ProdModule (V W : LeftModule R)
  : LeftModule R
  := MakeLeftModule R (ProdAbGroup V W)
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
  refine (@MakeLinearMap R (ProdModule V W) V (@π1 SetCat _ V W) _ _);
    constructor; intros; reflexivity.
Defined.
Next Obligation.
  refine (@MakeLinearMap R (ProdModule V W) W (@π2 SetCat _ V W) _ _);
    constructor; intros; reflexivity.
Defined.
Next Obligation.
  intros U f g.
  unshelve eexists (@MakeLinearMap R U (ProdModule X Y)
    (@pair SetCat SetCat_HasProduct X Y U f g) _ _).
  - constructor. intros x y. split.
    + exact (map_mul (f := f) x y).
    + exact (map_mul (f := g) x y).
  - constructor. intros a x. split.
    + exact (map_scale (f := f) a x).
    + exact (map_scale (f := g) a x).
  - split.
    + split; intro x; reflexivity.
    + intros k E.
      exact (that (@product_pair_unique SetCat _ X Y U f g) k E).
Defined.

End ModuleProducts.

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
  symmetry. exact (fst (H ((1 : K), (0 : K)))).
Qed.

End Plane.
