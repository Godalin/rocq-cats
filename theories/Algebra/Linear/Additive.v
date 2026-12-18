From Cats Require Export
  Algebra.Linear.Category
  Algebra.Group.Preadditive.

(** * Preadditivity of Modules

    Each scalar distributes over vector sums. This ensures that
    pointwise sums and negatives remain linear over any ring. *)

(** * 模范畴的预加性

    每个标量的作用对向量加法满足分配律。
    因此在任意环上，逐点和与相反映射仍然线性。 *)

Section LinearAddition.
Context {R : Ring}.

#[global, program]
Instance ModuleCat_HasHomAddition
  : HasHomAddition (ModuleCat R)
  := {|hom_add_group := LinearMapS_HasAbGroup|}.

#[global, program]
Instance ModuleCat_IsBilinear
  : IsBilinear (ModuleCat R)
  :=
  {|comp_add_l := _
  ; comp_add_r := _
  |}.
Next Obligation. intro x. apply (fst h.2). Qed.
Next Obligation. intro x. reflexivity. Qed.

#[global]
Instance ModuleForgetF_IsAdditiveF
  : IsAdditiveF (ModuleForgetF R).
Proof. constructor. intros V W f g x. reflexivity. Qed.

End LinearAddition.
