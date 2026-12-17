From Cats Require Export
  Algebra.Linear.Core
  Algebra.Group.Preadditive.
From Cats Require Import
  Instance.Set.Core.
From Cats.Set Require Import
  Subset.

Local Open Scope algebra_scope.
Local Open Scope additive_scope.
Local Open Scope linear_scope.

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

Program Definition linear_id (V : LeftModule R)
  : LinearMapS V V
  := (id_resp; _).
Next Obligation. split; intros x y; reflexivity. Qed.

Program Definition linear_comp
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

End Linearity.

(** ** Modules over One Ring

    Forgetting the action keeps the same maps and
    their addition laws. *)

(** ** 固定环上的模

    忘掉作用后保留原映射及其加法保持律。 *)

Section ModuleCategory.
Context (R : Ring).

Program Definition ModuleCat
  : Cat
  := MakeCat (LeftModule R)
    {|CatHomSet := LinearMapS
    ; cat_id := linear_id
    ; cat_comp _ _ _ := linear_comp
    |}.
Next Obligation.
  intros g g' E f f' H x. transitivity (g.1 (f'.1 x)).
  - apply (func_proper g.1). apply H.
  - apply E.
Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Program Definition ModuleForgetF
  : Fct ModuleCat AbGroupCat
  := MakeFct
    {|fobj V := V
    ; fmap _ _ := linear_add_map
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E x. apply E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

End ModuleCategory.

Definition VectorSpaceCat (K : Field)
  := ModuleCat K.

(** ** Evaluation at One

    A linear map out of the regular module is determined by the
    image of one. Conversely every vector defines such a map. *)

(** ** 在单位元处求值

    从正则模出发的线性映射由一的像确定。
    反过来每个向量都给出这样的映射。 *)

Section Evaluation.
Context {R : Ring} (V : LeftModule R).

Program Definition orbit_linear (x : V)
  : LinearMapS (RegularModule R) V
  := (orbit_resp x; (orbit_additive x, _)).
Next Obligation. apply scale_mul. Qed.

Program Definition eval_one_iso
  : LinearMapS (RegularModule R) V ≅[SetCat] V
  := (MakeFunS_resp {|resp_func f := f.1 (1 : R)|};
      (MakeFunS_resp {|resp_func := orbit_linear|}; (_, _))).
Next Obligation. intros f g E. apply E. Qed.
Next Obligation.
  intros x y H a. apply scale_proper; [reflexivity|exact H].
Qed.
Next Obligation.
  intros f a. transitivity (f.1 ((a : R) ⋅ 1)).
  - symmetry. apply (snd f.2).
  - apply (func_proper f.1). apply mul_unit_r.
Qed.
Next Obligation. intro x. apply scale_one. Qed.

End Evaluation.
