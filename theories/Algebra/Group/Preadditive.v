From Cats Require Export
  Algebra.Group.Category
  Cat.Preadditive.
From Cats.Set Require Import
  Constant.

#[local]
Open Scope additive_scope.

(** * Preadditivity of Abelian Groups

    Composition distributes over pointwise addition.
    The outer map preserves sums by its homomorphism law. *)

(** * 阿贝尔群范畴的预加性

    复合对逐点加法满足分配律，外层映射由同态律保持加法。 *)

#[global, program]
Instance AbGroupHom_HasAbGroup (A B : AbGroup)
  : HasAbGroup (@HomSet AbGroupCat A B)
  := @InducedS_HasAbGroup A B (MonoidMap A B)
      (MonoidMapToFunS_resp A B)
      (λ f g, MonoidMapOfMul (MakeMagmaMap (@sum_resp A B f g)))
      (MonoidMapOfMul (MakeMagmaMap (const[A] (0 : B))))
      (λ f, MonoidMapOfMul (MakeMagmaMap (@neg_resp A B f)))
      _ _ _.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

#[global, program]
Instance AbGroupCat_HasHomAddition
  : HasHomAddition AbGroupCat
  := {|hom_add_group := AbGroupHom_HasAbGroup|}.

#[global, program]
Instance AbGroupCat_IsBilinear
  : IsBilinear AbGroupCat
  :=
  {|comp_add_l := _
  ; comp_add_r := _
  |}.
Next Obligation. intro x. exact (map_mul (f := h) (f x) (g x)). Qed.
Next Obligation. intro x. reflexivity. Qed.
