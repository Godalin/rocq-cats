From Cats Require Export Cat.Diagram.CocycleProduct.
From Cats.Set.Simplicial Require Export Cocycle.Coefficients.
From Cats Require Import Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import Product.

(** * Product Coefficients and Pointwise Products

    The comparison retains the original coordinate cocycles and is inverse
    in specified equality, without identifying their law records. *)

(** * 积系数与点态积

    比较保留原坐标 cocycle，并按指定相等互逆，不识别其定律记录。 *)

(** ** Natural Coordinate Comparison

    Fix two coefficient monoids with independent native sizes and common
    ambient simplex and equality bounds. Set products are the existing
    explicitly named pointwise choice. *)

(** ** 自然坐标比较

    固定原生大小独立的两个系数幺半群，以及共同的单形与相等环境上界。
    广集积使用已有且显式命名的点态选择。 *)

Section ModelProduct.
Universes u p.
Context (M N : Monoid).
Let X : Fct (Δ^op) SetCat@{u p _ _} := Z²(M).
Let Y : Fct (Δ^op) SetCat@{u p _ _} := Z²(N).
Let P : Fct (Δ^op) SetCat@{u p _ _} := Z²(CocycleProductMonoid M N).
Let Q := @PointwiseProductF _ _ SetCat_HasProduct X Y.

(** Read the two native coefficient projections. *)

(** 读取两个原生系数投影。 *)

Definition CocycleProductSplitN : P ⇒ Q
  := PointwisePairN (Δ^op) SetCat (CocycleCoefficientN (CocycleProductFstF M N))
      (CocycleCoefficientN (CocycleProductSndF M N)).

(** Pair the supplied coordinate cocycles without choosing new labels. *)

(** 配对给定坐标 cocycle，不选择新标签。 *)

Program Definition CocycleProductJoinN : Q ⇒ P
  := MakeNat
    {|nt n := MakeFunS_resp
        {|resp_func c := Lift (TwoCocyclePair (lower (fst c)) (lower (snd c)))|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros [c d] [c' d'] [H K]. refine {|lower := _|}.
  apply two_cocycle_pair_proper; [exact (lower H) | exact (lower K)].
Qed.
Next Obligation.
  intros [c d]. refine {|lower := _|}.
  intros x y z h k. split; reflexivity.
Qed.

(** The selected join is a two-sided inverse of the split. *)

(** 选定合并是拆分的双侧逆。 *)

Definition cocycle_product_split_is_iso (n : nat)
  : is_iso (CocycleProductSplitN n).
Proof.
  exists (CocycleProductJoinN n). split.
  - intros c. refine {|lower := _|}. apply two_cocycle_pair_η.
  - intros [c d]. split; refine {|lower := _|}.
    + apply two_cocycle_pair_β1.
    + apply two_cocycle_pair_β2.
Defined.

(** A natural isomorphism with the same selected split and join. *)

(** 带有同一选定拆分与合并的自然同构。 *)

Definition cocycle_product_iso : P ≅N Q
  := (CocycleProductSplitN; cocycle_product_split_is_iso).

(** The first projection agrees with the original coefficient action. *)

(** 第一投影等于原系数作用。 *)

Lemma cocycle_product_projection1
  : (PointwiseFstN (Δ^op) SetCat X Y ∘Nv CocycleProductSplitN) ≈N
      CocycleCoefficientN (CocycleProductFstF M N).
Proof. intros n c. reflexivity. Qed.

(** The second projection agrees with the original coefficient action. *)

(** 第二投影等于原系数作用。 *)

Lemma cocycle_product_projection2
  : (PointwiseSndN (Δ^op) SetCat X Y ∘Nv CocycleProductSplitN) ≈N
      CocycleCoefficientN (CocycleProductSndF M N).
Proof. intros n c. reflexivity. Qed.

End ModelProduct.
