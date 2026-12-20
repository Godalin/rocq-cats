From Cats Require Export
  Algebra.Magma.Core.

#[local]
Open Scope algebra_scope.

(** * Magmas and Their Homomorphisms

    Restrict setoid maps to those preserving multiplication.
    Pointwise equality ignores the preservation witness. *)

(** * 原群及其同态

    将广集映射限制为保持乘法的映射，逐点相等忽略保乘法见证。 *)

Minks.Mixin IsMagmaMap (M N : Magma) (f : M →r N)
  :=
  { map_mul (x y : M) : f (x ⋅ y) ≈S f x ⋅ f y
  }.

Arguments map_mul {_ _ _ _} _ _.

Minks.Struct MagmaMap (M N : Magma)
  over  underlyingMap : FunS_resp M N
  with  isMultiplicative
        : IsMagmaMap [M, N, underlyingMap].

Arguments MakeMagmaMap {_ _} _ {_}.

(** Multiplication preservation is invariant under pointwise
    equality. *)

(** 保乘法性质在逐点相等下不变。 *)

#[global]
Instance IsMagmaMap_proper (M N : Magma)
  : Proper (carrier_equiv (M →S N) ==> iffT)
      (IsMagmaMap M N).
Proof.
  intros f g E. split; intros H; constructor; intros x y.
  - rewrite <- (E (x ⋅ y)), <- (E x), <- (E y).
    apply map_mul.
  - rewrite (E (x ⋅ y)), (E x), (E y). apply map_mul.
Qed.

#[global, program]
Instance id_resp_IsMagmaMap (M : Magma)
  : IsMagmaMap M M id_resp
  := {|map_mul := _|}.
Next Obligation. reflexivity. Qed.

#[global, program]
Instance comp_resp_IsMagmaMap {M N P : Magma}
    (g : N →r P) (f : M →r N)
    `{!IsMagmaMap N P g} `{!IsMagmaMap M N f}
  : IsMagmaMap M P (g ∘r f)
  := {|map_mul := _|}.
Next Obligation.
  transitivity (g (f x ⋅ f y)).
  - apply (func_proper g). apply map_mul.
  - apply map_mul.
Qed.

Arguments comp_resp_IsMagmaMap {_ _ _ _ _} _ _.
