From Cats Require Export Instance.Set.Simplicial.Cocycle.Core.
From Cats Require Import Algebra.Monoid.Category Cat.Preorder Cat.Terminal.

(** * A Terminal Cocycle Model

    The singleton coefficient monoid is an existing codiscrete category's
    endomorphism monoid. Its cocycle model is terminal among all simplicial
    sets, with a selected native unit-labelled map. *)

(** * 终 Cocycle 模型

    单元素系数幺半群是已有余离散范畴的自态射幺半群。其 cocycle 模型在所有
    单纯集合中为终对象，带有选定的原生单位标记映射。 *)

(** Native coefficient, equality and law sizes remain separate. *)

(** 原生系数、相等与定律大小保持分离。 *)

Definition CocycleUnitMonoid@{h e l} : Monoid@{h e l}
  := EndMonoid (CodiscreteCat@{Set h e l} unit) tt.

(** ** The Unit-Labelled Natural Map

    Fix the coefficient sizes and independent ambient simplex bounds.
    Every source is an arbitrary simplicial set, not a cocycle model. *)

(** ** 单位标记自然映射

    固定系数大小及独立单形环境上界。每个源都是任意单纯集合，不限于 cocycle 模型。 *)

Section TerminalModel.
Universes h e l u p.
Let T : Fct (Δ^op) SetCat@{u p _ _} := Z²(CocycleUnitMonoid@{h e l}).

(** All triangle labels are the selected monoid unit. *)

(** 所有三角形标签均为选定幺半群单位。 *)

Program Definition CocycleUnitN (A : Fct (Δ^op) SetCat@{u p _ _}) : A ⇒ T
  := MakeNat
    {|nt n := MakeFunS_resp {|resp_func _ := {|lower := UnitTwoCocycle|}|}|}
    {|nat_naturality := _|}.
Next Obligation. intros a b H. refine {|lower := _|}. intros x y z v w. exact tt. Qed.
Next Obligation. intros a. refine {|lower := _|}. intros x y z v w. exact tt. Qed.

(** The candidate terminal property retains this actual map for every source. *)

(** 候选终性质为每个源保留此实际映射。 *)

Definition cocycle_unit_terminal : @is_terminal (FctCat (Δ^op) SetCat@{u p _ _}) T.
Proof.
  intros A. exists (CocycleUnitN A). split; [exact I |].
  intros f _ n a. refine {|lower := _|}. intros x y z g k. exact tt.
Defined.

End TerminalModel.
