From Cats Require Export
  Algebra.Group.Abelian
  Algebra.Monoid.Morphism.
From Cats Require Import
  Algebra.Group.Equation.
From Cats.Set Require Import
  Constant
  Induced.

#[local]
Open Scope algebra_scope.

(** * Homomorphisms of Setoid Groups

    A homomorphism of the underlying monoids sends a left inverse to
    a left inverse. Uniqueness in the target identifies it with the
    chosen inverse, using only the specified equality. *)

(** * 广集群的同态

    底层幺半群的同态把左逆送到左逆。目标群中逆的唯一性保证它与选定
    的逆按指定相等关系相等。 *)

Lemma group_map_inv {G H : Group}
    (f : MonoidMap G H) (x : G)
  : f (x⁻¹) ≈S (f x)⁻¹.
Proof.
  apply inv_unique.
  rewrite <- map_mul, mul_inv_l. apply map_one.
Qed.

(** The image of the unit is idempotent. Cancellation in the target
    group forces it to be the unit, even if the
    source is only a monoid. *)

(** 单位元的像是幂等元。由目标群的消去律，它必为单位元，
    源端只需是幺半群。 *)

Lemma magma_map_unit {G : Group} {M : Monoid}
    {f : M →r G}
    (H : IsMagmaMap M G f)
  : f 1 ≈S 1.
Proof.
  apply (mul_cancel_l (f 1)).
  transitivity (f (1 ⋅ 1)).
  - symmetry. exact (map_mul (IsMagmaMap := H) 1 1).
  - rewrite mul_unit_l, mul_unit_r. reflexivity.
Qed.

(** Recover the unit by cancellation in the target. *)

(** 用目标群的消去律恢复保幺性。 *)

Definition MonoidMapOfMul {M : Monoid} {G : Group}
    (f : MagmaMap M G)
  : MonoidMap M G
  := MonoidMapOfMagmaMap f
      {|map_one := magma_map_unit (MagmaMap_isMultiplicative M G f)|}.

(** ** Additive Maps

    On abelian groups the same magma law expresses additivity. *)

(** ** 加法映射

    保持和的保相等映射由消去律保持零元，再由唯一性保持相反数。 *)

#[local]
Open Scope additive_scope.

Section AdditiveMaps.
Context {A B : AbGroup} {f : A →r B} (H : IsMagmaMap A B f).

Lemma additive_zero
  : f 0 ≈S 0.
Proof. exact (magma_map_unit H). Qed.

Lemma additive_neg (x : A)
  : f (- x) ≈S - (f x).
Proof.
  apply (@inv_unique B).
  rewrite <- (map_mul (IsMagmaMap := H) (- x) x), mul_inv_l.
  apply additive_zero.
Qed.

End AdditiveMaps.

(** Preservation of sums suffices to construct a group map. *)

(** 仅需保持加法即可构造群同态。 *)

Definition AddMapOfSums {A B : AbGroup}
    {f : A →r B} (H : IsMagmaMap A B f)
  : MonoidMap A B
  := MonoidMapOfMul f.

Arguments AddMapOfSums {_ _ _} & _.

(** ** Pointwise Addition

    Lift the abelian group laws along evaluation. Only the
    pointwise behaviour of the three operations is needed. *)

(** ** 逐点加法

    沿求值提升阿贝尔群律，只需给出三种运算的逐点行为。 *)

Section Pointwise.
Context {A : SetC} {B : AbGroup}.

#[program]
Definition sum_resp (f g : A →r B)
  : A →r B
  := MakeFunS_resp {|resp_func x := f x + g x|}.
Next Obligation. intros x y H. rewrite H. reflexivity. Qed.

#[program]
Definition neg_resp (f : A →r B)
  : A →r B
  := MakeFunS_resp {|resp_func x := - (f x)|}.
Next Obligation. intros x y H. rewrite H. reflexivity. Qed.

Context {F : Type} (eval : F → A →r B)
  (add : F → F → F) (zero : F) (neg : F → F)
  (add_at : ∀ f g x, eval (add f g) x ≈S eval f x + eval g x)
  (zero_at : ∀ x, eval zero x ≈S 0)
  (neg_at : ∀ f x, eval (neg f) x ≈S - (eval f x)).

(** Compare the represented maps pointwise. *)

(** 逐点比较所表示的映射。 *)

#[program]
Definition InducedS_HasAbGroup
  : HasAbGroup (InducedS (A →S B) F eval)
  := MakeHasAbGroup _
    {|mul := add
    ; mul_proper := _
    |}
    {|mul_assoc := _|}
    {|mul_unit := zero
    ; isUnit :=
      {|mul_unit_l := _
      ; mul_unit_r := _
      |}
    |}
    {|inv := neg
    ; isInv :=
      {|mul_inv_l := _
      ; mul_inv_r := _
      |}
    |}
    {|mul_comm := _|}.
Next Obligation.
  intros f f' E g g' H x. rewrite !add_at.
  apply mul_proper; [apply E|apply H].
Qed.
Next Obligation. intro t. rewrite !add_at. apply mul_assoc. Qed.
Next Obligation.
  intro t. rewrite add_at, zero_at. apply mul_unit_l.
Qed.
Next Obligation.
  intro t. rewrite add_at, zero_at. apply mul_unit_r.
Qed.
Next Obligation.
  intro t. rewrite add_at, neg_at, zero_at. apply mul_inv_l.
Qed.
Next Obligation.
  intro t. rewrite add_at, neg_at, zero_at. apply mul_inv_r.
Qed.
Next Obligation. intro t. rewrite !add_at. apply mul_comm. Qed.

End Pointwise.

(** ** Closure of Additive Maps

    Commutativity exchanges the middle terms in a sum of sums.
    Inversion on the abelian group preserves their order. *)

(** ** 加法映射的封闭性

    交换律允许交换四项和的中间两项。阿贝尔群的逆运算保持相加的次序。 *)

Section Sums.
Context {A B : AbGroup}.

#[global, program]
Instance sum_resp_IsMagmaMap {f g : A →r B}
    `{!IsMagmaMap A B f} `{!IsMagmaMap A B g}
  : IsMagmaMap A B (sum_resp f g)
  := {|map_mul := _|}.
Next Obligation.
  cbn. rewrite !map_mul.
  exact (@mul_interchange B _ (f x) (f y) (g x) (g y)).
Qed.

#[global, program]
Instance neg_resp_IsMagmaMap {f : A →r B}
    `{!IsMagmaMap A B f}
  : IsMagmaMap A B (neg_resp f)
  := {|map_mul := _|}.
Next Obligation.
  cbn. rewrite map_mul.
  exact (@inv_mul_comm B _ (f x) (f y)).
Qed.

#[global, program]
Instance zero_IsMagmaMap
  : IsMagmaMap A B (const[A] (0 : B))
  := {|map_mul := _|}.
Next Obligation. symmetry. apply mul_unit_l. Qed.

End Sums.
