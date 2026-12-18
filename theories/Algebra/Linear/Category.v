From Cats Require Export
  Algebra.Linear.Morphism
  Algebra.Group.Category.
From Cats Require Import
  Instance.Set.Core.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope linear_scope.

(** * Modules over One Ring

    Forgetting the action keeps the same maps and
    their addition laws. *)

(** * 固定环上的模

    忘掉作用后保留原映射及其加法保持律。 *)

Section ModuleCategory.
Context (R : Ring).

#[program]
Definition ModuleCat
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

#[program]
Definition ModuleForgetF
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

#[program]
Definition eval_one_iso
  : LinearMapS (RegularModule R) V ≅[SetCat] V
  := (MakeFunS_resp {|resp_func f := f.1 (1 : R)|};
      (MakeFunS_resp {|resp_func := orbit_linear V|}; (_, _))).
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
