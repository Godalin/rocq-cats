From Cats Require Export
  Algebra.Magma.Morphism
  Algebra.Monoid.Core.

#[local]
Open Scope algebra_scope.

(** * Monoid Homomorphisms

    A monoid map preserves the unit in addition to the operation.
    [IsMonoidMap] collects both laws on a fixed map. *)

(** * 幺半群同态

    幺半群同态除了保持运算，还保持单位元。
    [IsMonoidMap] 汇集固定映射上的两条定律。 *)

Minks.Mixin IsUnital (M N : Monoid) (f : M →r N)
  :=
  { map_unit : f 1 ≈S 1 }.

Arguments map_unit {_ _ _ _}.

Minks.Struct MonoidMap (M N : Monoid)
  extends MagmaMap M N
  with  isUnital : IsUnital [M, N, underlyingMap]
  exports IsMonoidMap [underlyingMap].

Arguments MakeMonoidMap {_ _} & _ _ _.
Arguments MonoidMapOfMagmaMap {_ _} & _ _.
Arguments MonoidMapOfIsMonoidMap {_ _} & _ _.
Arguments MonoidMapToIsMonoidMap {_ _} _.

(** Both requirements are invariant under pointwise equality. *)

(** 保幺性和保运算性均在逐点相等下不变。 *)

#[global]
Instance IsUnital_proper (M N : Monoid)
  : Proper (carrier_equiv (M →S N) ==> iffT)
    (IsUnital M N).
Proof.
  intros f g E. split; intro H; constructor.
  - rewrite <- (E 1). apply map_unit.
  - rewrite (E 1). apply map_unit.
Qed.

#[global]
Instance IsMonoidMap_proper (M N : Monoid)
  : Proper (carrier_equiv (M →S N) ==> iffT) (IsMonoidMap M N).
Proof.
  intros f g E. split; intros [Hm Hu]; constructor.
  - rewrite <- E. exact Hm.
  - rewrite <- E. exact Hu.
  - rewrite E. exact Hm.
  - rewrite E. exact Hu.
Qed.

#[global, program]
Instance id_resp_IsUnital (M : Monoid)
  : IsUnital M M id_resp
  := {|map_unit := _|}.
Next Obligation. reflexivity. Qed.

#[global, program]
Instance comp_resp_IsUnital {M N P : Monoid}
    (g : N →r P) (f : M →r N)
    `{!IsUnital N P g} `{!IsUnital M N f}
  : IsUnital M P (g ∘r f)
  := {|map_unit := _|}.
Next Obligation.
  transitivity (g 1).
  - apply (func_proper g). apply map_unit.
  - apply map_unit.
Qed.
