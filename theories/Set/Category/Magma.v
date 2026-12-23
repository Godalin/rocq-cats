From Cats Require Import Algebra.Magma.Core.
From Cats.Set.Category Require Import Product.

Local Open Scope algebra_scope.

(** * Magma Multiplication on a Product Set *)

(** * 乘积广集上的原群乘法 *)

(** A magma's multiplication gives a respectful map from the product set.
    This construction needs neither associativity nor a unit; internal
    monoid objects reuse it through their inherited magma. *)

(** 原群乘法给出从乘积广集出发的保相等映射。此构造无须结合律或单位元；
    内部幺半群对象通过继承的原群复用它。 *)

Program Definition set_magma_mul_resp (M : Magma)
  : M ×S M →r M
  := MakeFunS_resp {|resp_func p := fst p ⋅ snd p|}.
Next Obligation.
  intros [x y] [x' y'] [Hx Hy].
  exact (@bop_proper _ (Magma_hasMagma M) x x' Hx y y' Hy).
Defined.
