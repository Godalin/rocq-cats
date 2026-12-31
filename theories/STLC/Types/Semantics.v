From Cats Require Export
  STLC.Types.Core.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope cat_scope.

(** Interpret the type constructors by the selected CCC structures. *)

(** 以选定 CCC 结构解释类型构造器。 *)

Fixpoint TyI {B : Type} {C : CCC} (I : B → C) (A : Ty B)
  : C
  := match A with
  | ty_base b => I b
  | ty_unit => 1
  | ty_prod A U => (TyI I A × TyI I U)%ob
  | ty_arr A U => (TyI I U ^ TyI I A)%ob
  end.
