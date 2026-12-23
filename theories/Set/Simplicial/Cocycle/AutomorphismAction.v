From Cats.Set.Simplicial Require Export Cocycle.Automorphisms.
From Cats.Set.Simplicial Require Import Cocycle.CoefficientInverses.
From Cats Require Import
  Algebra.Group.Category
  Cat.Groupoid.Functor.
From Cats.Set.Category Require Import Core.

(** * Faithful Action on Original Coefficients

    Triangle recovery defines the action, not a regular action on the much
    larger set of automorphisms. The original coefficient and equality
    sizes remain independent of the group of actual model maps. *)

(** * 在原系数上的忠实作用

    三角形恢复定义此作用，它并非在大得多的自同构集合上的正则作用。
    原系数与相等大小保持独立于实际模型映射群。 *)

(** ** Detecting Actual Maps

    Fix arbitrary source and target coefficient monoids and ambient sizes.
    Pointwise equality of recovered actions detects all actual model maps. *)

(** ** 检测实际映射

    固定任意源与目标系数幺半群及环境大小。恢复作用的逐点相等检测所有实际模型映射。 *)

Section Detection.
Universes u p.
Context {M N : Monoid}
    (a b : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)).

(** No equality of coefficient functors or their preservation fields is used. *)

(** 不使用系数函子或其保持性字段的相等。 *)

Lemma cocycle_recovered_action_eq_iff
  : a ≈N b ↔
      (∀ x : M, @fmap _ _ (CocycleRecoveredF a) tt tt x ≈S
        @fmap _ _ (CocycleRecoveredF b) tt tt x).
Proof.
  split.
  - intros H x. apply (func_proper (two_cocycle_triangle_value_resp (M := N))).
    exact (H 2 (two_cocycle_triangle_resp x)).
  - intro H. transitivity (CocycleCoefficientN (CocycleRecoveredF a)).
    + symmetry. apply cocycle_map_recovery_η.
    + transitivity (CocycleCoefficientN (CocycleRecoveredF b)).
      * apply (snd (cocycle_coefficient_eq_iff _ _)). exact H.
      * apply cocycle_map_recovery_η.
Qed.

End Detection.

(** ** The Coefficient Action Functor

    Fix a native coefficient monoid and the model's ambient bounds. The
    target setoid is the original small monoid carrier, not the map group. *)

(** ** 系数作用函子

    固定原生系数幺半群及模型环境上界。目标广集是原来的小幺半群载体，而非映射群。 *)

Section Action.
Universes h e l u p.
Context (M : Monoid@{h e l}).
Let G := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.

(** Use the recovered action on coefficients with its original respectfulness. *)

(** 使用系数上的恢复作用及其原有保相等性。 *)

Program Definition CocycleAutActionF : Fct B(G) SetCat@{h e _ _}
  := MakeFct
    {|fobj _ := M
    ; fmap _ _ f := MakeFunS_resp
        {|resp_func x := @fmap _ _ (CocycleRecoveredF f.1) tt tt x|}
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros x y H. exact (@fmap_proper _ _ _ _ (isFct (CocycleRecoveredF f.1)) tt tt x y H).
Qed.
Next Obligation.
  intros f g H x. apply (fst (cocycle_recovered_action_eq_iff f.1 g.1) H).
Qed.
Next Obligation. intros x. exact (two_cocycle_triangle_β (M := M) x). Qed.
Next Obligation. intros x. exact (cocycle_recovered_comp g.1 f.1 x). Qed.

(** Equality of actions on all coefficients reflects the actual group equality. *)

(** 在所有系数上作用相等反映实际群相等。 *)

Lemma cocycle_aut_action_faithful : is_faithful CocycleAutActionF.
Proof.
  intros [] [] f g H. apply (snd (cocycle_recovered_action_eq_iff f.1 g.1)).
  exact H.
Qed.

(** Each action map is invertible using the image of its stored group inverse. *)

(** 每个作用映射均可逆，使用其所存群逆的像。 *)

Definition cocycle_aut_action_is_iso (g : G)
  : is_iso (@fmap _ _ CocycleAutActionF tt tt g)
  := gpd_fmap_iso CocycleAutActionF
       (X := tt) (Y := tt) g.

End Action.
