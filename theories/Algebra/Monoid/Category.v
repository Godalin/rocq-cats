From Cats Require Export
  Algebra.Monoid.Core
  Algebra.Semigroup.Category.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core.

Local Open Scope algebra_scope.

(** * Monoids and Single-Object Categories

    Multiplication [g ⋅ f] is categorical composition [g ∘ f]. The object
    type is literally [unit], viewed at any object level [o]. The arrow
    and equality levels are those of the original setoid. *)

(** * 幺半群与单对象范畴

    乘法 [g ⋅ f] 解释为范畴复合 [g ∘ f]。对象类型确为 [unit]，可置于任意
    对象宇宙 [o]。态射及其相等沿用原广集的宇宙。 *)

Program Definition MonoidOneObjCat@{u p l o} (M : Monoid@{u p l})
  : Cat@{o u p l l}
  := MakeCat unit
    {|CatHomSet _ _ := M
    ; cat_id _ := 1
    ; cat_comp _ _ _ g f := g ⋅ f
    ; cat_comp_proper _ _ _ := mul_proper
    ; cat_comp_id_r _ _ := mul_unit_r
    ; cat_comp_id_l _ _ := mul_unit_l
    ; cat_comp_assoc _ _ _ _ := mul_assoc
    |}.

(** Use the smallest object universe by default. Repeated occurrences
    of [B(M)] then share the native universe of [unit]. *)

(** 简写默认选最小对象宇宙，使各处 [B(M)] 共用 [unit] 的原生宇宙。 *)

Notation "'B(' M ')'" := (MonoidOneObjCat@{_ _ _ Set} M)
  (at level 0, format "B( M )")
  : cat_scope.

(** Identities extend the existing endomorphism semigroup to a monoid.
    This provides the reverse construction in particular for a specified
    singleton category, without storing composition a second time. *)

(** 恒等箭头将已有自态射半群扩展为幺半群；特别地，这给出指定单对象范畴的
    反向构造，不重复保存复合。 *)

Program Definition EndHasUnit (C : Cat) (X : C)
  : @HasUnit (HomSet X X) (hasMagma (EndMagma C X))
  :=
  {|mul_unit := id[X]
  ; isUnit :=
      {|mul_unit_l := comp_id_l
      ; mul_unit_r := comp_id_r
      |}
  |}.

(** The existing monoid presentation reuses the selected endomorphism
    semigroup and its identity extension without rebuilding composition. *)

(** 现有幺半群呈现复用选定自态射半群及恒等扩充，不重建复合。 *)

Definition EndMonoid (C : Cat) (X : C)
  : Monoid
  := MonoidOfSemigroup (EndSemigroup C X) (EndHasUnit C X).

(** The inclusion of the endomorphism monoid sends its sole object
    to [X] and keeps each arrow unchanged. *)

(** 自态射幺半群的嵌入把唯一对象送到 [X]，保持各个态射不变。 *)

Program Definition EndMonoidInclusionF (C : Cat) (X : C)
  : Fct (MonoidOneObjCat (EndMonoid C X)) C
  := MakeFct
    {|fobj _ := X
    ; fmap _ _ f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
