From Cats Require Export
  Algebra.Linear.Core
  Algebra.Group.Morphism.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope additive_scope.
#[local]
Open Scope linear_scope.

(** * Linear Maps

    A linear map is an additive map commuting with scalar action.
    Equality compares its values on vectors. *)

(** * 线性映射

    线性映射是与数乘交换的加法映射，相等只比较它在向量上的取值。 *)

Minks.Mixin IsScaleMap {R : Ring} (V W : LeftModule R)
    (f : V →r W)
  :=
  { map_scale (a : R) (x : V) : f (a • x) ≈S a • f x
  }.

Arguments map_scale {_ _ _ _ _} _ _.

Minks.Struct LinearMap {R : Ring} (V W : LeftModule R)
  extends MagmaMap V W
  with  isMultiplicative as isAdditive,
        isScaleMap : IsScaleMap [R, V, W, underlyingMap].

Arguments MakeLinearMap {_ _ _} & _ _ _.
Arguments LinearMapOfMagmaMap {_ _ _} & _ _.

(** ** Maps over a Fixed Ring

    The inherited magma law is additivity. Cancellation in
    the target gives the missing zero law. *)

(** ** 固定环上的映射

    继承的原群同态律表达加性，目标群的消去律给出保零性。 *)

Section AdditiveLaws.
Context {R : Ring} {V W : LeftModule R} (f : LinearMap V W).

Definition linear_add_map
  : MonoidMap V W
  := MonoidMapOfMagmaMap f _.

Lemma linear_map_add (x y : V)
  : f (x + y) ≈S f x + f y.
Proof. apply map_bop. Qed.

Lemma linear_map_zero
  : f 0 ≈S 0.
Proof. exact (map_unit (f := linear_add_map)). Qed.

Lemma linear_map_neg (x : V)
  : f (- x) ≈S - (f x).
Proof. exact (group_map_inv linear_add_map x). Qed.

End AdditiveLaws.

(** Over a fixed ring, identities and composites commute with
    scalar multiplication. *)

(** 固定标量环后，恒等映射和复合映射都与数乘交换。 *)

Section Linearity.
Context {R : Ring}.

#[global, program]
Instance id_resp_IsScaleMap (V : LeftModule R)
  : IsScaleMap V V id_resp
  := {|map_scale := _|}.
Next Obligation. reflexivity. Qed.

#[global, program]
Instance comp_resp_IsScaleMap {U V W : LeftModule R}
    (g : V →r W) (f : U →r V)
    `{!IsScaleMap V W g} `{!IsScaleMap U V f}
  : IsScaleMap U W (g ∘r f)
  := {|map_scale := _|}.
Next Obligation.
  transitivity (g (a • f x)).
  - apply (func_proper g). apply map_scale.
  - apply map_scale.
Qed.

(** Scalar multiplication defines the linear map sending one to
    the chosen vector. *)

(** 数乘给出把一送到指定向量的线性映射。 *)

#[global, program]
Instance orbit_resp_IsScaleMap {V : LeftModule R} (x : V)
  : IsScaleMap (RegularModule R) V (orbit_resp x)
  := {|map_scale := _|}.
Next Obligation. apply scale_mul. Qed.

Definition orbit_linear (V : LeftModule R) (x : V)
  : LinearMap (RegularModule R) V
  := orbit_resp x.

End Linearity.
