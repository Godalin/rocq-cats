From Cats Require Export
  Cat.CCC.Core
  Cat.Limit.Basis
  Topos.Sub.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Pullback.

(** * Elementary Toposes *)

(** * 初等拓扑斯 *)

(** Extend a chosen cartesian closed category by pullbacks and a subobject
    classifier. The classifier uses the parent's selected terminal object.
    Well-pointedness, choice and natural numbers are additional structures,
    not requirements of an elementary topos. *)

(** 为一个选定笛卡尔闭范畴增加拉回和子对象分类子。
    分类子使用父结构选定的终对象；良点性、选择和自然数是额外结构，
    并非初等拓扑斯的要求。 *)

(** The two parents share one category and one terminal object.
    Classification uses that same terminal object. *)

(** 两个父结构共享底层范畴和终对象。分类子使用同一个终对象。 *)

Minks.Struct Topos
  extends CCC, FiniteLimitCat
  with  hasSubObjClassifier : HasSubObjClassifier.
