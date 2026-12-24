From Cats Require Export
  Algebra.Monoid.Category
  Cat.Zero
  Algebra.Semigroup.Bounds.
From Cats.Set Require Import Constant.

#[local]
Open Scope algebra_scope.

(** * The Trivial Monoid

    Preserving the unit forces the image of the sole element.
    This makes the singleton initial as well as terminal. *)

(** * 平凡幺半群

    保幺性确定了唯一元素的像，
    因此单点幺半群既是始对象也是终对象。 *)

#[program]
Definition TrivialMonoid
  : Monoid
  := MonoidOfSemigroup TrivialSemigroup
    {|bop_unit := tt
    ; isUnit := _
    |}.
Next Obligation. constructor; intros; exact tt. Qed.

Definition TrivialMonoid_zero
  : @is_zero_obj MonoidCat TrivialMonoid.
Proof.
  split.
  - intro M.
    unshelve eexists (@MakeMonoidMap TrivialMonoid M
      (const[TrivialMonoid] (1 : M)) _ _).
    + constructor. intros. symmetry. apply unit_l.
    + constructor. reflexivity.
    + split; [exact I |]. intros f _ [].
      exact (@map_unit TrivialMonoid M f _).
  - intro M.
    unshelve eexists (@MonoidMapOfMagmaMap M TrivialMonoid
      (TrivialMagma_terminal M).1 _).
    + constructor. exact tt.
    + split; [exact I |]. intros f _ x. exact tt.
Defined.

#[global]
Instance MonoidCat_HasZeroObj
  : HasZeroObj MonoidCat
  := Build_HasZeroObj MonoidCat TrivialMonoid TrivialMonoid_zero.

(** The singleton multiplication is commutative. *)

(** 单点幺半群的乘法满足交换律。 *)

#[program]
Definition TrivialCommMonoid
  : CommMonoid
  := CommMonoidOfMonoid TrivialMonoid _.
Next Obligation. constructor. intros. exact tt. Qed.

#[global]
Instance CommMonoidCat_HasZeroObj
  : HasZeroObj CommMonoidCat
  := Build_HasZeroObj CommMonoidCat TrivialCommMonoid
    (InducedCat_zero CommMonoidToMonoid TrivialCommMonoid
      TrivialMonoid_zero).
