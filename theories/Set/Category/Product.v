From Cats Require Import
  Cat.Core
  Cat.Product.Core.
From Cats.Set.Category Require Import Core.

(** * Products in the Category of Setoids *)

(** * 广集范畴中的积 *)

(** The product setoid with componentwise equality. *)

(** 具有逐分量相等的乘积广集。 *)

Program Definition ProdS_HasEquiv (X Y : SetC)
  : HasEquiv (X * Y)
  :=
  {|set_equiv := ProdEq [≈S] [≈S]
  |}.

(** Pack the selected equality as [ProdS]. *)

(** 用选定的相等关系打包广集 [ProdS]。 *)

Canonical ProdS (X Y : SetC)
  : SetC
  := MakeSetC (X * Y) (ProdS_HasEquiv X Y).

Infix "×S" := ProdS
  (at level 40)
  : set_scope.

(** Chosen products with computational mediators, extracted from their
    universal property. Equality is pointwise setoid equivalence. *)

(** 从泛性质提取可计算中介，构造选定积；相等使用逐点指定相等。 *)

Global Program Instance SetCat_HasProduct
  : HasProduct SetCat
  :=
  {|Prod := ProdS
  ; π1 X Y := MakeFunS_resp {|resp_func := fst|}
  ; π2 X Y := MakeFunS_resp {|resp_func := snd|}
  |}.
Next Obligation. intros [x y] [x' y'] [H1 H2]. exact H1. Defined.
Next Obligation. intros [x y] [x' y'] [H1 H2]. exact H2. Defined.
Next Obligation.
  intros Z f g.
  unshelve notypeclasses refine ((MakeFunS_resp {|resp_func := _|}); _).
  - exact (λ z, (f z, g z)).
  - intros z z' Hz. split; apply func_proper; exact Hz.
  - split.
    + split; intros z; reflexivity.
    + intros k [H1 H2] z.
      specialize (H1 z). specialize (H2 z).
      change (fst (k z) ≈S f z) in H1.
      change (snd (k z) ≈S g z) in H2.
      destruct (k z) as [x y]. split; assumption.
Defined.
