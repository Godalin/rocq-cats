From Cats Require Export
  Cat.WellPointed
  Instance.Set.Terminal.
From Cats Require Import
  Instance.Set.Core.
From Cats.Set Require Import
  Constant.

(** * Global Points of Setoids

    Every element gives a constant map out of the singleton. Testing
    equality on these maps gives pointwise equality of respectful maps. *)

(** * 广集的全局点

    每个元素都给出从单元素广集出发的常值映射。在这些映射上检验相等，
    即可得到保相等映射的逐点相等。 *)

Program Definition SetCat_IsWellPointed
  : IsWellPointed SetCat_HasTerminal
  := {|well_pointed_ext X Y f g H := _|}.
Next Obligation. intro x. exact (H (const_resp UnitS x) tt). Qed.
