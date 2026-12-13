From Cats Require Export
  Cat.Cartesian.Core
  Cat.Monoidal.Symmetric
  Cat.Induced.
From Cats Require Import
  Cat.Terminal
  Cat.Product.Transport.

Local Open Scope monoidal_scope.

(** * Freyd Categories

    Values have chosen finite products. Computations form a symmetric
    premonoidal category on those same objects, and pure maps are central
    and strictly preserve the structure. An ambient functor supplies the
    hom-sets; reindexing its codomain by value objects makes the actual
    inclusion identity on objects, without a bijection or object-map
    equality. Unused ambient objects play no role.

    Strict preservation of chosen tensor/unit objects is witnessed by
    native object equality. Every arrow law uses the corresponding
    explicit boundary transports and specified hom equality; no equality
    of functions, functor records or law witnesses is required. *)

(** * Freyd 范畴

    值具有选定有限积。计算在同一批对象上构成对称预幺半范畴，纯映射为中心
    态射并严格保持结构。环境函子提供 Hom 广集；以值对象重索引其余域，使
    实际嵌入在对象上恒等，无需求对象双射或对象映射的相等。未使用的环境
    对象不参与构造。

    选定张量／单位对象的严格保持性由对象原生相等见证。每个态射定律均使用
    对应的显式边界运输及指定 Hom 相等，不要求函数、函子记录或定律见证相等。 *)

(** Reindex the computation category on the pure functor's value objects. *)

(** 按纯函子的值对象重索引计算范畴。 *)

Definition FreydComputations {C K : Cat} (F : Fct C K)
  : Cat
  := InducedCat C F.

(** Choose the structure and strict preservation witnesses on this pure
    functor. Its induced computation category is not another choice. *)

(** 在该纯函子上选定结构及严格保持见证。其诱导计算范畴并非另一项选择。 *)

Minks.Mixin HasFreyd {C K : Cat} (F : Fct C K)
  :=
  (** Select cartesian values and symmetric premonoidal computations. *)

  (** 选定笛卡尔值结构及对称预幺半计算结构。 *)

  { hasValueTerminal :: HasTerminal C
  ; hasValueProduct :: HasProduct C
  ; hasSymPremonoidal
    :: HasSymPremonoidal (FreydComputations F)

  (** Tensor and unit agree on objects. The chosen equality witnesses
      determine every boundary transport below. *)

  (** 张量及单位在对象上一致。选定相等见证确定以下全部边界运输。 *)

  ; freyd_tensor_objects (X Y : @Ob C)
    : @Prod C hasValueProduct X Y =
        tensor (C := FreydComputations F) X Y
  ; freyd_unit_object
    : @Term C hasValueTerminal =
        (𝐈 : FreydComputations F)

  (** Pure maps commute with arbitrary computations in both positions. *)

  (** 纯映射在两个位置均与任意计算交换。 *)

  ; freyd_pure_central {X Y : @Ob C} (f : Hom X Y)
    : is_central (C := FreydComputations F) (fmap F f)

  (** Preserve each context action across the same object boundaries. *)

  (** 跨同一对象边界保持每种上下文作用。 *)

  ; freyd_map_left {X Y : @Ob C} (Z : @Ob C) (f : Hom X Y)
    : @eq_to_hom (FreydComputations F) _ _ (freyd_tensor_objects Z Y) ∘
        fmap F (id[Z] × f) ≈
        tensor_l (C := FreydComputations F) Z (fmap F f) ∘
          @eq_to_hom (FreydComputations F) _ _ (freyd_tensor_objects Z X)
  ; freyd_map_right {X Y : @Ob C} (Z : @Ob C) (f : Hom X Y)
    : @eq_to_hom (FreydComputations F) _ _ (freyd_tensor_objects Y Z) ∘
        fmap F (f × id[Z]) ≈
        tensor_r (C := FreydComputations F) Z (fmap F f) ∘
          @eq_to_hom (FreydComputations F) _ _ (freyd_tensor_objects X Z)

  (** Preserve the unitors, transporting the tensor and the unit together. *)

  (** 保持单位子，同时运输张量及单位对象。 *)

  ; freyd_unit_l (X : @Ob C)
    : fmap F (π2 : Hom (1 × X) X) ≈
        (tensor_unitor_l (C := FreydComputations F) X).1 ∘
          @eq_to_hom (FreydComputations F) _ _
            (eq_trans (freyd_tensor_objects 1 X)
              (f_equal (λ Q, tensor (C := FreydComputations F) Q X) freyd_unit_object))
  ; freyd_unit_r (X : @Ob C)
    : fmap F (π1 : Hom (X × 1) X) ≈
        (tensor_unitor_r (C := FreydComputations F) X).1 ∘
          @eq_to_hom (FreydComputations F) _ _
            (eq_trans (freyd_tensor_objects X 1)
              (f_equal (λ Q, tensor (C := FreydComputations F) X Q) freyd_unit_object))

  (** Both nested tensor boundaries are transported coherently. *)

  (** 相干地运输两个嵌套张量边界。 *)

  ; freyd_assoc (X Y Z : @Ob C)
    : @eq_to_hom (FreydComputations F) _ _
        (eq_trans (freyd_tensor_objects X (Y × Z)%ob)
          (f_equal (λ Q, tensor (C := FreydComputations F) X Q) (freyd_tensor_objects Y Z))) ∘
        fmap F (@product_assoc C hasValueProduct X Y Z).1 ≈
        (tensor_assoc (C := FreydComputations F) X Y Z).1 ∘
          @eq_to_hom (FreydComputations F) _ _
            (eq_trans (freyd_tensor_objects (X × Y)%ob Z)
              (f_equal (λ Q, tensor (C := FreydComputations F) Q Z) (freyd_tensor_objects X Y)))

  (** Preserve symmetry as well as the premonoidal structure. *)

  (** 除预幺半结构外还保持对称性。 *)

  ; freyd_symmetry (X Y : @Ob C)
    : @eq_to_hom (FreydComputations F) _ _ (freyd_tensor_objects Y X) ∘
        fmap F (⟨π2, π1⟩ : Hom (X × Y) (Y × X)) ≈
        tensor_sym (C := FreydComputations F) X Y ∘
          @eq_to_hom (FreydComputations F) _ _ (freyd_tensor_objects X Y)
  }.

(** A complete Freyd category retains the native pure functor and precisely
    the structure on it. *)

(** 完整 Freyd 范畴保留原生纯函子及恰好该函子上的结构。 *)

Minks.Struct FreydCat (C K : Cat)
  over freydFunctor : Fct C K
  with  hasFreyd as hasFreyd : HasFreyd [C, K, freydFunctor].

Arguments MakeFreydCat {_ _} _ _.
Arguments FreydCatToFct {_ _} _.
Arguments hasFreyd {_ _} _.

(** The actual value inclusion has identity object map by construction.
    It reuses the same pure-arrow action and retains its universe levels. *)

(** 实际值嵌入的对象映射按构造为恒等。它复用同一纯态射作用并保留其宇宙层级。 *)

Definition FreydPureF {C K : Cat} (F : FreydCat C K)
  : Fct C (FreydComputations F)
  := InducedF F.
