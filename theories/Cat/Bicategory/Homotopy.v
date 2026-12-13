From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Bicategory.Core.

Local Open Scope bicat_scope.

(** * The One-dimensional Shadow of a Bicategory

    Retain the objects and 1-cells, comparing parallel 1-cells by an
    invertible 2-cell. No quotient of representatives is constructed. *)

(** * 双范畴的一维影子

    保留对象与一胞，用可逆二胞比较平行一胞，不构造代表元的商类型。 *)

Program Definition BicatHomotopyCat (K : Bicat)
  : Cat
  := MakeCat K
    {|CatHomSet X Y :=
      {|carrier := X →₁ Y
      ; carrier_equiv := @iso (HomCat X Y)
      ; carrier_setoid := iso_Equivalence
      |}
    ; cat_id X := 𝟙₁ X
    ; cat_comp X Y Z g f := g ∘₁ f
    |}.
Next Obligation.
  intros g g' Hg f f' Hf.
  exists (Hg.1 ⋆ Hf.1).
  apply (fct_is_iso (comp1F X Y Z)
    (X := (g, f)) (Y := (g', f')) (Hg.1, Hf.1)).
  exists (Hg.2.1, Hf.2.1). split; split.
  - exact (fst Hg.2.2).
  - exact (fst Hf.2.2).
  - exact (snd Hg.2.2).
  - exact (snd Hf.2.2).
Defined.
Next Obligation. exact (unitor_r f; unitor_r_iso f). Defined.
Next Obligation. exact (unitor_l f; unitor_l_iso f). Defined.
Next Obligation.
  exact (associator f g h; associator_iso f g h).
Defined.
