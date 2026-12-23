From Cats.Set.Simplicial Require Export Cocycle.Product.
From Cats Require Export Data.Bool.CocycleSwap.
From Cats Require Import
  Data.Bool.CocycleEquivalences
  Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import Product.

(** * The Two-Boolean Model as an Actual Product

    The general comparison applies to the already chosen pair coefficient
    model. Swapping its coefficients becomes exchange of the two factors. *)

(** * 两 Boolean 模型作为实际积

    一般比较适用于已有选定积系数模型，其系数交换对应两个因子的交换。 *)

(** The same pointwise product, with both actual Boolean cocycles retained. *)

(** 同一点态积，保留两份实际 Boolean cocycle。 *)

Definition BoolCocycleSquare : Fct (Δ^op) SetCat@{Set Set _ _}
  := @PointwiseProductF _ _ SetCat_HasProduct BoolCocycleModel BoolCocycleModel.

(** The selected general comparison has the existing pair model as source. *)

(** 选定一般比较以已有积模型为源。 *)

Definition bool_cocycle_product_iso : BoolPairCocycleModel ≅N BoolCocycleSquare
  := cocycle_product_iso BoolS_Monoid BoolS_Monoid.

(** Exchange of actual factors uses the existing pointwise pairing. *)

(** 实际因子的交换使用已有点态配对。 *)

Definition BoolCocycleExchangeN : BoolCocycleSquare ⇒ BoolCocycleSquare
  := PointwisePairN (Δ^op) SetCat
      (PointwiseSndN (Δ^op) SetCat BoolCocycleModel BoolCocycleModel)
      (PointwiseFstN (Δ^op) SetCat BoolCocycleModel BoolCocycleModel).

(** The comparison intertwines the original swap and factor exchange. *)

(** 比较使原交换与因子交换相容。 *)

Lemma bool_cocycle_product_swap
  : (bool_cocycle_product_iso.1 ∘Nv BoolPairSwapN) ≈N
      (BoolCocycleExchangeN ∘Nv bool_cocycle_product_iso.1).
Proof. intros n c. split; refine {|lower := _|}; intros x y z f g; reflexivity. Qed.
