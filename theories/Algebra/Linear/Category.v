From Cats Require Export
  Algebra.Linear.Morphism
  Algebra.Group.Category.
From Cats Require Import
  Cat.Restricted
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
Definition ModuleRestriction
  : HomRestriction AbGroupCat (LeftModule R) (LeftModuleToAbGroup R)
  :=
  {|arrow := LinearMap
  ; underlying _ _ := linear_add_map
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition ModuleCat
  : Cat
  := RestrictedCat ModuleRestriction.

Definition ModuleForgetF
  : Fct ModuleCat AbGroupCat
  := RestrictedInclusionF ModuleRestriction.

#[global]
Instance linear_map_proper (V W : LeftModule R)
  : Proper (@HomEq ModuleCat V W ==> [≈S])
      (LinearMapToFunS_resp V W)
  := fmap_proper (IsFct := isFct ModuleForgetF).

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
  : @HomSet (ModuleCat R) (RegularModule R) V ≅[SetCat] V
  := (MakeFunS_resp {|resp_func f := f (1 : R)|};
      (MakeFunS_resp {|resp_func := orbit_linear V|}; (_, _))).
Next Obligation. intros f g E. apply E. Qed.
Next Obligation.
  intros x y H a. apply scale_proper; [reflexivity|exact H].
Qed.
Next Obligation.
  intros f a. transitivity (f ((a : R) ⋅ 1)).
  - symmetry.
    exact (map_scale
      (IsScaleMap := LinearMap_isScaleMap (RegularModule R) V f)
      a (1 : R)).
  - apply (func_proper f). apply mul_unit_r.
Qed.
Next Obligation. intro x. apply scale_one. Qed.

End Evaluation.
