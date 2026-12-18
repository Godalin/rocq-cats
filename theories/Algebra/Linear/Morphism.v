From Cats Require Export
  Algebra.Linear.Core
  Algebra.Group.Morphism.
From Cats.Set Require Import
  Subset.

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

Section Linearity.
Context {R : Ring}.

Definition is_linear {V W : LeftModule R}
    (f : V →r W)
  := is_additive f ∧ ∀ (a : R) (x : V), f (a • x) ≈S a • f x.

Definition LinearMapS (V W : LeftModule R)
  : SetC
  := SubsetS (V →S W) (@is_linear V W).

Definition linear_add_map {V W : LeftModule R}
    (f : LinearMapS V W)
  : AddMapS V W
  := AddMapOfSums (fst f.2).

#[program]
Definition linear_id (V : LeftModule R)
  : LinearMapS V V
  := (id_resp; _).
Next Obligation. split; intros x y; reflexivity. Qed.

#[program]
Definition linear_comp
    {U V W : LeftModule R}
    (g : LinearMapS V W) (f : LinearMapS U V)
  : LinearMapS U W
  := (g.1 ∘r f.1; _).
Next Obligation.
  destruct f as [f [Hf Kf]], g as [g [Hg Kg]]. split.
  - intros x y. transitivity (g (f x + f y)).
    + apply (func_proper g). apply Hf.
    + apply Hg.
  - intros a x. transitivity (g (a • f x)).
    + apply (func_proper g). apply Kf.
    + apply Kg.
Qed.

(** The default addition on linear maps is pointwise. *)

(** 线性映射默认采用逐点加法。 *)

#[global, program]
Instance LinearMapS_HasAbGroup
    (V W : LeftModule R)
  : HasAbGroup (LinearMapS V W)
  := @SubsetS_HasAbGroup V W (@is_linear V W) _ _ _.
Next Obligation.
  rename X into Hf, X0 into Hg. split.
  - exact (sum_additive (fst Hf) (fst Hg)).
  - intros a x. cbn. rewrite (snd Hf a x), (snd Hg a x).
    symmetry. apply scale_sum.
Qed.
Next Obligation.
  split; [apply zero_additive|].
  intros a x. symmetry. apply scale_zero_r.
Qed.
Next Obligation.
  rename X into Hf. split; [exact (neg_additive (fst Hf))|].
  intros a x. cbn. rewrite (snd Hf a x). symmetry. apply scale_neg_r.
Qed.

(** Each vector gives a linear map from the regular module. *)

(** 每个向量给出从正则模出发的线性映射。 *)

#[program]
Definition orbit_linear (V : LeftModule R)
    (x : V)
  : LinearMapS (RegularModule R) V
  := (orbit_resp x; (orbit_additive x, _)).
Next Obligation. apply scale_mul. Qed.

End Linearity.
