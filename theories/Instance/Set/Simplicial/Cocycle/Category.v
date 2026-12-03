From Cats Require Export
  Instance.Set.Simplicial.Cocycle.Terminal
  Instance.Set.Simplicial.Cocycle.ProductUniversal.
From Cats Require Import Cat.Induced Cat.Cartesian.Core Cat.Terminal Cat.Product.Core.

(** * A Cartesian Category of Actual Cocycle Models

    Objects are coefficient monoids at fixed native sizes, arrows are all
    actual simplicial maps, and equality is NatEq. Finite-product choices
    are explicitly named, not installed by importing the module. *)

(** * 实际 Cocycle 模型的笛卡尔范畴

    对象为固定原生大小的系数幺半群，态射为所有实际单纯映射，相等为 NatEq。
    有限积选择显式命名，不因导入模块而启用。 *)

(** ** Fixed Native and Ambient Sizes

    The existing induced category retains every ambient arrow and equality
    witness. Object indices need not be distinct as simplicial models. *)

(** ** 固定原生与环境大小

    已有诱导范畴保留每个环境态射及相等见证，不要求对象索引作为单纯模型互异。 *)

Section ModelCategory.
Universes h e l u p.

(** Select the model family without changing its hom-set operations. *)

(** 选取模型族而不改变其 Hom 广集运算。 *)

Definition CocycleModelCat : Cat
  := @InducedCat (FctCat (Δ^op) SetCat@{u p _ _}) Monoid@{h e l}
      (λ M, Z²(M)).

(** Inclusion keeps each actual simplicial map as its native arrow. *)

(** 嵌入保留每个实际单纯映射为其原生态射。 *)

Definition CocycleModelInclusionF : Fct CocycleModelCat (FctCat (Δ^op) SetCat@{u p _ _})
  := InducedInclusionF Monoid@{h e l} (λ M, Z²(M)).

(** Explicit singleton-model terminal choice, using the general terminal UP. *)

(** 显式单元素模型终选择，使用一般终泛性质。 *)

Program Definition CocycleModel_HasTerminal : HasTerminal CocycleModelCat
  := {|Term := CocycleUnitMonoid@{h e l}|}.
Next Obligation. intros M. exact (cocycle_unit_terminal Z²(M)). Defined.

(** Explicit product choice, using the accepted full model product UP. *)

(** 显式积选择，使用已接收的完整模型积泛性质。 *)

Program Definition CocycleModel_HasProduct : HasProduct CocycleModelCat
  := {|Prod M N := CocycleProductMonoid M N
     ; π1 M N := CocycleCoefficientN (CocycleProductFstF M N)
     ; π2 M N := CocycleCoefficientN (CocycleProductSndF M N)|}.
Next Obligation. intros A. exact (cocycle_model_product_universal X Y Z²(A)). Defined.

(** The same terminal cone remains terminal among all simplicial sets. *)

(** 同一终锥在所有单纯集合中仍为终锥。 *)

Definition cocycle_model_inclusion_terminal
  : is_terminal (CocycleModelInclusionF (@Term CocycleModelCat CocycleModel_HasTerminal))
  := cocycle_unit_terminal.

(** The same product cones remain universal for every ambient source. *)

(** 同一积锥对每个环境源仍满足泛性质。 *)

Definition cocycle_model_inclusion_product (M N : CocycleModelCat)
  : is_product (CocycleModelInclusionF M) (CocycleModelInclusionF N)
      (CocycleModelInclusionF (@Prod CocycleModelCat CocycleModel_HasProduct M N))
      (fmap CocycleModelInclusionF (@π1 CocycleModelCat CocycleModel_HasProduct M N))
      (fmap CocycleModelInclusionF (@π2 CocycleModelCat CocycleModel_HasProduct M N))
  := cocycle_model_product_universal M N.

(** Assemble the same category and the two same selected components. *)

(** 装配同一范畴及同两个选定组件。 *)

Definition CocycleModelCart : CartCat
  := MakeCartCat CocycleModelCat CocycleModel_HasTerminal CocycleModel_HasProduct.

End ModelCategory.
