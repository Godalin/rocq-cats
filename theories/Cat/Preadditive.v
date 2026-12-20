From Cats Require Export
  Algebra.Group.Morphism
  Cat.Core
  Cat.Functor.Core.
From Cats Require Import
  Cat.Groupoid.Core
  Cat.Induced.

(** * Preadditive Categories

    Equip each existing hom-setoid with an additive group.
    Composition will preserve sums separately in each argument. *)

(** * 预加性范畴

    在每个已有的态射广集上赋予加法群结构，
    再要求复合分别保持两个变元的和。 *)

Minks.Mixin HasHomAddition (C : Cat)
  :=
  { hom_add_group (X Y : C) : HasAbGroup (HomSet X Y)
  }.

Arguments hom_add_group {_ _} _ _.

Definition HomGroup {C : Cat} `{!HasHomAddition C} (X Y : C)
  : AbGroup
  := let G := hom_add_group X Y in
     AbGroupOfHasAbGroup (HomSet X Y).

Definition hom_add {C : Cat} `{!HasHomAddition C} {X Y : C}
  : Hom X Y → Hom X Y → Hom X Y
  := @mul _ (AbGroup_hasMagma (HomGroup X Y)).

Infix "+ₕ" := hom_add
  (at level 50, left associativity)
  : hom_scope.

Global Instance hom_add_proper {C : Cat} `{!HasHomAddition C}
    {X Y : C}
  : Proper (≈[X,Y] ==> ≈[X,Y] ==> ≈[X,Y]) hom_add.
Proof. apply mul_proper. Qed.

Minks.Mixin IsBilinear (C : Cat)
  extends HasHomAddition C
  :=
  { comp_add_l {X Y Z : C} (h : Hom Y Z) (f g : Hom X Y)
      : h ∘ (f +ₕ g) ≈ h ∘ f +ₕ h ∘ g
  ; comp_add_r {X Y Z : C} (g h : Hom Y Z) (f : Hom X Y)
      : (g +ₕ h) ∘ f ≈ g ∘ f +ₕ h ∘ f
  }.

Arguments comp_add_l {_ _ _ _ _ _} _ _ _.
Arguments comp_add_r {_ _ _ _ _ _} _ _ _.

Minks.Struct PreadditiveCat
  over  category : Cat
  with  hasHomAddition : HasHomAddition,
        isBilinear : IsBilinear
  exports HasPreadditive.

(** The action of an additive functor on each hom-set preserves
    sums. Preservation of zero and negatives then follows. *)

(** 加性函子在每个态射广集上的作用保持和，因而保持零元和相反数。 *)

Minks.Mixin IsAdditiveF {C D : Cat}
    `{!HasHomAddition C} `{!HasHomAddition D} (F : Fct C D)
  :=
  { fmap_add {X Y : C} (f g : Hom X Y)
      : fmap F (f +ₕ g) ≈ fmap F f +ₕ fmap F g
  }.

Minks.Struct AdditiveFct (C D : Cat)
    `{HC : !HasHomAddition C} `{HD : !HasHomAddition D}
  over  additiveFunctor : Fct C D
  with  isAdditiveF : IsAdditiveF [C, D, HC, HD, additiveFunctor].

Definition AdditiveFctCat (C D : Cat)
    `{!HasHomAddition C} `{!HasHomAddition D}
  := @InducedCat (FctCat C D) (AdditiveFct C D)
       (AdditiveFctToFct C D).

(** ** Bilinear Composition

    Both partial applications use the existing respectful maps. *)

(** ** 双线性复合

    两个偏应用都沿用已有的保相等映射。 *)

Section Composition.
Context {C : Cat} `{!HasPreadditive C} {X Y Z : C}.

#[global, program]
Instance comp_l_resp_IsMagmaMap (g : Hom Y Z)
  : IsMagmaMap (HomGroup X Y) (HomGroup X Z) g _*
  := {|map_mul := _|}.
Next Obligation. apply comp_add_l. Qed.

#[global, program]
Instance comp_r_resp_IsMagmaMap (f : Hom X Y)
  : IsMagmaMap (HomGroup Y Z) (HomGroup X Z) f^*
  := {|map_mul := _|}.
Next Obligation. apply comp_add_r. Qed.

End Composition.
