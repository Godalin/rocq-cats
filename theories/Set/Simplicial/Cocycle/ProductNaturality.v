From Cats Require Export Cat.Diagram.CocycleProductMap.
From Cats.Set.Simplicial Require Export Cocycle.Product.
From Cats Require Import Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import Product.

(** * Naturality of the Cocycle Product Comparison

    Independent coefficient changes act through the existing pointwise
    product transformation. Both split and the specified join commute. *)

(** * Cocycle 积比较的自然性

    独立系数变化通过已有点态积变换作用；拆分与指定合并均与之交换。 *)

(** ** The Two Comparison Squares

    Fix four independent coefficient monoids and the two supplied functors.
    The ambient simplex and equality bounds are chosen independently. *)

(** ** 两个比较方块

    固定四个独立系数幺半群及两个给定函子，独立选择单形与相等环境上界。 *)

Section ComparisonSquares.
Universes u p.
Context {M N M' N' : Monoid} (F : Fct B(M) B(M')) (G : Fct B(N) B(N')).
Let A : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M') := CocycleCoefficientN F.
Let B : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N') := CocycleCoefficientN G.

(** Splitting a changed product retains exactly the two changed coordinates. *)

(** 拆分变化后的积恰好保留两个变化后的坐标。 *)

Lemma cocycle_product_split_naturality
  : (CocycleProductSplitN M' N' ∘Nv
      (CocycleCoefficientN (CocycleProductMapF F G) :
        (Z²(CocycleProductMonoid M N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ _)) ≈N
      (PointwiseProductN A B ∘Nv CocycleProductSplitN M N).
Proof.
  intros n c. split; refine {|lower := _|}.
  - apply two_cocycle_product_map_fst.
  - apply two_cocycle_product_map_snd.
Qed.

(** The inverse comparison keeps the same supplied pair of changed cocycles. *)

(** 逆比较保留同一对给定的变化后 cocycle。 *)

Lemma cocycle_product_join_naturality
  : (CocycleCoefficientN (CocycleProductMapF F G) ∘Nv
      (CocycleProductJoinN M N :
        @PointwiseProductF _ SetCat@{u p _ _} SetCat_HasProduct Z²(M) Z²(N) ⇒ _)) ≈N
      (CocycleProductJoinN M' N' ∘Nv PointwiseProductN A B).
Proof.
  intros n [c d]. refine {|lower := _|}. apply two_cocycle_product_map_pair.
Qed.

End ComparisonSquares.

(** ** Identity and Successive Changes

    The actual product-coefficient transformations inherit the existing
    coefficient-action identity and composition laws. *)

(** ** 恒等与依次变化

    实际积系数变换继承已有系数作用的恒等与复合定律。 *)

Section TransformationLaws.
Universes u p.
Context {M N : Monoid}.

(** Identity changes give the actual identity model map. *)

(** 恒等变化给出实际恒等模型映射。 *)

Lemma cocycle_product_coefficient_id
  : (CocycleCoefficientN
      (CocycleProductMapF (IdF : Fct B(M) B(M)) (IdF : Fct B(N) B(N))) :
      (Z²(CocycleProductMonoid M N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ _) ≈N IdN.
Proof.
  transitivity (CocycleCoefficientN (IdF : Fct B(CocycleProductMonoid M N) _)).
  - apply (snd (cocycle_coefficient_eq_iff _ _)). apply cocycle_product_map_id.
  - apply cocycle_coefficient_id.
Qed.

(** Composite changes commute with actual model composition. *)

(** 复合变化与实际模型复合交换。 *)

Lemma cocycle_product_coefficient_comp {M' N' M'' N'' : Monoid}
    (F : Fct B(M) B(M')) (G : Fct B(N) B(N'))
    (F' : Fct B(M') B(M'')) (G' : Fct B(N') B(N''))
  : (CocycleCoefficientN (CocycleProductMapF (F' ∘F F) (G' ∘F G)) :
      (Z²(CocycleProductMonoid M N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ _) ≈N
      (CocycleCoefficientN (CocycleProductMapF F' G') ∘Nv
        CocycleCoefficientN (CocycleProductMapF F G)).
Proof.
  transitivity (CocycleCoefficientN
    (CocycleProductMapF F' G' ∘F CocycleProductMapF F G)).
  - apply (snd (cocycle_coefficient_eq_iff _ _)). apply cocycle_product_map_comp.
  - apply cocycle_coefficient_comp.
Qed.

End TransformationLaws.
