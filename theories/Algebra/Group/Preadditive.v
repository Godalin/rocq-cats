From Cats Require Export
  Algebra.Group.Category
  Cat.Preadditive.

(** * Preadditivity of Abelian Groups

    Composition distributes over pointwise addition.
    The outer map preserves sums by its homomorphism law. *)

(** * 阿贝尔群范畴的预加性

    复合对逐点加法满足分配律，外层映射由同态律保持加法。 *)

#[global, program]
Instance AbGroupCat_HasHomAddition
  : HasHomAddition AbGroupCat
  := {|hom_add_group := AddMapS_HasAbGroup|}.

#[global, program]
Instance AbGroupCat_IsBilinear
  : IsBilinear AbGroupCat
  :=
  {|comp_add_l := _
  ; comp_add_r := _
  |}.
Next Obligation. intro x. apply (snd h.2). Qed.
Next Obligation. intro x. reflexivity. Qed.
