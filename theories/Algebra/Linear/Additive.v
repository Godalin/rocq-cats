From Cats Require Export
  Algebra.Linear.Morphism.

(** * Preadditivity of Modules

    Each scalar distributes over vector sums. This ensures that
    pointwise sums and negatives remain linear over any ring. *)

(** * 模范畴的预加性

    每个标量的作用对向量加法满足分配律。
    因此在任意环上，逐点和与相反映射仍然线性。 *)

Section LinearAddition.
Context {R : Ring}.

(** The default addition on linear maps is pointwise. *)

(** 线性映射默认采用逐点加法。 *)

Global Program Instance LinearMapS_HasAbGroup
    (V W : LeftModule R)
  : HasAbGroup (LinearMapS V W)
  := @SubsetS_HasAbGroup V W (@is_linear R V W) _ _ _.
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

Global Program Instance ModuleCat_HasHomAddition
  : HasHomAddition (ModuleCat R)
  := {|hom_add_group := LinearMapS_HasAbGroup|}.

Global Program Instance ModuleCat_IsBilinear
  : IsBilinear (ModuleCat R)
  :=
  {|comp_add_l := _
  ; comp_add_r := _
  |}.
Next Obligation. intro x. apply (fst h.2). Qed.
Next Obligation. intro x. reflexivity. Qed.

Global Instance ModuleForgetF_IsAdditiveF
  : IsAdditiveF (ModuleForgetF R).
Proof. constructor. intros V W f g x. reflexivity. Qed.

End LinearAddition.
