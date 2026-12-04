From Cats Require Export
  Cat.Cartesian.Core.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Terminal
  Instance.Set.Product.

(** * The Cartesian Category of Setoids *)

(** * 广集的笛卡尔范畴 *)

(** Bundle the existing terminal and product setoids. Pass this bundle to clients that take a cartesian category. *)

(** 打包已有终广集与积广集。此结构包可直接传给接收笛卡尔范畴的客户端。 *)

Program Definition SetCat_Cart
  : CartCat
  := MakeCartCat SetCat SetCat_HasTerminal SetCat_HasProduct.

(** The fixed-category view uses the same terminal setoid and binary products. *)

(** 固定范畴接口使用同一终广集与二元积。 *)

Definition SetCat_HasCartesian
  : HasCartesian SetCat
  := CartCatToHasCartesian SetCat_Cart.
