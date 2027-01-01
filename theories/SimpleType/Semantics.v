From Cats Require Export
  SimpleType.Core.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope cat_scope.

(** * Interpreting Simple Types

    An interpretation of the labels extends to all types using
    the chosen terminal object, products and exponentials. *)

(** * 简单类型的解释

    利用选定的终对象、积和指数，把基类型标签的解释扩张到所有类型。 *)

Fixpoint TyI {B : Type} {C : CCC} (I : B → C) (A : Ty B)
  : C
  := match A with
     | ty_base b => I b
     | ty_unit => 1
     | ty_prod A U => (TyI I A × TyI I U)%ob
     | ty_arr A U => (TyI I U ^ TyI I A)%ob
     end.
