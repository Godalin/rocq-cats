From Cats Require Export
  Algebra.Linear.Category
  Algebra.Group.Preadditive.
From Cats.Set Require Import
  Constant.

#[local]
Open Scope additive_scope.
#[local]
Open Scope linear_scope.

(** * Preadditivity of Modules

    Each scalar distributes over vector sums. This ensures that
    pointwise sums and negatives remain linear over any ring. *)

(** * 模范畴的预加性

    每个标量的作用对向量加法满足分配律。
    因此在任意环上，逐点和与相反映射仍然线性。 *)

Section LinearAddition.
Context {R : Ring}.

#[global, program]
Instance sum_resp_IsScaleMap {V W : LeftModule R}
    {f g : V →r W} `{!IsScaleMap V W f} `{!IsScaleMap V W g}
  : IsScaleMap V W (@sum_resp V W f g)
  := {|map_scale := _|}.
Next Obligation.
  rewrite !map_scale. symmetry. apply scale_sum.
Qed.

#[global, program]
Instance zero_IsScaleMap (V W : LeftModule R)
  : IsScaleMap V W (const[V] (0 : W))
  := {|map_scale := _|}.
Next Obligation. symmetry. apply scale_zero_r. Qed.

#[global, program]
Instance neg_resp_IsScaleMap {V W : LeftModule R}
    {f : V →r W} `{!IsScaleMap V W f}
  : IsScaleMap V W (@neg_resp V W f)
  := {|map_scale := _|}.
Next Obligation. rewrite map_scale. symmetry. apply scale_neg_r. Qed.

#[global, program]
Instance LinearHom_HasAbGroup (V W : LeftModule R)
  : HasAbGroup (@HomSet (ModuleCat R) V W)
  := @InducedS_HasAbGroup V W (LinearMap V W)
      (LinearMapToFunS_resp V W)
      (λ f g, MakeLinearMap (@sum_resp V W f g))
      (MakeLinearMap (const[V] (0 : W)))
      (λ f, MakeLinearMap (@neg_resp V W f))
      _ _ _.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

#[global, program]
Instance ModuleCat_HasHomAddition
  : HasHomAddition (ModuleCat R)
  := {|hom_add_group := LinearHom_HasAbGroup|}.

#[global, program]
Instance ModuleCat_IsBilinear
  : IsBilinear (ModuleCat R)
  :=
  {|comp_add_l := _
  ; comp_add_r := _
  |}.
Next Obligation. intro x. exact (map_mul (f := h) (f x) (g x)). Qed.
Next Obligation. intro x. reflexivity. Qed.

#[global]
Instance ModuleForgetF_IsAdditiveF
  : IsAdditiveF (ModuleForgetF R).
Proof. constructor. intros V W f g x. reflexivity. Qed.

End LinearAddition.
