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

Definition HomGroup {C : Cat} `{!HasHomAddition C}
    (X Y : C)
  : AbGroup
  := AbGroupOfHasAbGroup _ (hom_add_group X Y).

Definition hom_add {C : Cat} `{!HasHomAddition C} {X Y : C}
  : Hom X Y → Hom X Y → Hom X Y
  := @bop _ (AbGroup_hasMagma (HomGroup X Y)).

Infix "+ₕ" := hom_add
  (at level 50, left associativity)
  : hom_scope.

Global Instance hom_add_proper {C : Cat}
    `{!HasHomAddition C} {X Y : C}
  : Proper (≈[X,Y] ==> ≈[X,Y] ==> ≈[X,Y]) hom_add.
Proof. apply bop_proper. Qed.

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
  extends CatBase
  with  hasHomAddition : HasHomAddition,
        isBilinear : IsBilinear
  exports HasPreadditive.

(** The action of an additive functor on each hom-set preserves
    sums. Preservation of zero and negatives then follows. *)

(** 加性函子在每个态射广集上的作用保持和，因而保持零元和相反数。 *)

Minks.Mixin IsAdditiveF {C D : Cat}
    `{!HasHomAddition C} `{!HasHomAddition D}
    (F : Fct C D)
  :=
  { fmap_add {X Y : C} (f g : Hom X Y)
      : fmap F (f +ₕ g) ≈ fmap F f +ₕ fmap F g
  }.

Minks.Struct AdditiveFct (C D : Cat)
    `{HC : !HasHomAddition C} `{HD : !HasHomAddition D}
  over  additiveFunctor : Fct C D
  with  isAdditiveF : IsAdditiveF [C, D, HC, HD, additiveFunctor].

(** Identity and composition preserve hom-set addition. No
    bilinearity of composition in the categories is needed. *)

(** 恒等函子和加性函子的复合保持态射加法，
    无需假设各范畴的复合满足双线性。 *)

#[global]
Instance IdF_IsAdditiveF (C : Cat) `{!HasHomAddition C}
  : IsAdditiveF (@IdF C).
Proof. constructor. intros X Y f g. reflexivity. Qed.

#[global]
Instance CompF_IsAdditiveF {C D E : Cat}
    `{!HasHomAddition C} `{!HasHomAddition D} `{!HasHomAddition E}
    (G : Fct D E) (F : Fct C D)
    `{!IsAdditiveF G} `{!IsAdditiveF F}
  : IsAdditiveF (G ∘F F).
Proof.
  constructor. intros X Y f g. cbn.
  transitivity (fmap G (fmap F f +ₕ fmap F g)).
  - apply fmap_proper. apply fmap_add.
  - apply fmap_add.
Qed.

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
  := {|map_bop := _|}.
Next Obligation. apply comp_add_l. Qed.

#[global, program]
Instance comp_r_resp_IsMagmaMap (f : Hom X Y)
  : IsMagmaMap (HomGroup Y Z) (HomGroup X Z) f^*
  := {|map_bop := _|}.
Next Obligation. apply comp_add_r. Qed.

End Composition.

(** The additive zero exists even without a zero object. *)

(** 即使没有零对象，态射加法也有零元。 *)

Definition hom_zero {C : Cat} `{!HasHomAddition C}
    {X Y : C}
  : Hom X Y
  := @bop_unit _ _ (AbGroup_hasUnit (HomGroup X Y)).

Notation "'0ₕ'"
  := hom_zero
  (at level 0)
  : hom_scope.

(** ** Additive Units in Hom-Sets

    Each hom-group supplies a zero independently of composition. *)

(** ** 态射集的加法单位元

    每个态射群自带零元，无需复合的性质。 *)

Section HomUnits.
Context {C : Cat} `{!HasHomAddition C} {X Y : C}.

Lemma hom_add_zero_l (f : Hom X Y)
  : 0ₕ +ₕ f ≈ f.
Proof. exact (unit_l (f : HomGroup X Y)). Qed.

Lemma hom_add_zero_r (f : Hom X Y)
  : f +ₕ 0ₕ ≈ f.
Proof. exact (unit_r (f : HomGroup X Y)). Qed.

End HomUnits.

(** ** Composition with Zero

    Both partial compositions are additive maps between groups,
    so preservation of zero follows from preservation of sums. *)

(** ** 与零态射复合

    复合的两个偏应用都是群之间的加性映射，因此由保加性推出保零性。 *)

Section Absorption.
Context {C : Cat} `{!HasPreadditive C} {X Y Z : C}.

Lemma comp_hom_zero (g : Hom Y Z)
  : g ∘ 0ₕ ≈ @hom_zero C _ X Z.
Proof.
  exact (@map_unit (HomGroup X Y) (HomGroup X Z) (g _*) _).
Qed.

Lemma hom_zero_comp (f : Hom X Y)
  : 0ₕ ∘ f ≈ @hom_zero C _ X Z.
Proof.
  exact (@map_unit (HomGroup Y Z) (HomGroup X Z) f^* _).
Qed.

End Absorption.

(** ** Opposite Preadditive Categories

    Reverse the arguments of the hom-group. Left and right
    distributivity exchange roles. *)

(** ** 反范畴的预加结构

    将态射群的两个参数交换，左右分配律也随之互换。 *)

#[global, program]
Instance Op_HasHomAddition (C : Cat) `{!HasHomAddition C}
  : HasHomAddition (C^op)
  := {|hom_add_group X Y := hom_add_group (C := C) Y X|}.

#[global, program]
Instance Op_IsBilinear (C : Cat) `{!HasPreadditive C}
  : IsBilinear (C^op)
  :=
  {|comp_add_l := _
  ; comp_add_r := _
  |}.
Next Obligation. exact (comp_add_r (C := C) f g h). Qed.
Next Obligation. exact (comp_add_l (C := C) f g h). Qed.
