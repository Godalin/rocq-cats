From Cats Require Export
  Algebra.Monoid.Core
  Algebra.Semigroup.Category.
From Cats Require Import
  Cat.Core.

Local Open Scope algebra_scope.

(** * Monoids and Single-Object Categories

    Multiplication [g ⋅ f] is categorical composition [g ∘ f]. The object
    type is literally [unit], viewed at any object level [o]. The arrow
    and equality levels are those of the original setoid. *)

(** * 幺半群与单对象范畴

    乘法 [g ⋅ f] 解释为范畴复合 [g ∘ f]。对象类型确为 [unit]，可置于任意
    对象宇宙 [o]。态射及其相等沿用原广集的宇宙。 *)

Program Definition MonoidCat@{u p l o} (M : Monoid@{u p l})
  : Cat@{o u p l l}
  :=
  {|Ob := unit
  ; HomSet _ _ := M
  ; id _ := 1
  ; comp _ _ _ g f := g ⋅ f
  ; comp_proper _ _ _ := mul_proper
  ; comp_id_r _ _ := mul_unit_r
  ; comp_id_l _ _ := mul_unit_l
  ; comp_assoc _ _ _ _ := mul_assoc
  |}.

(** Use the smallest object universe by default. Repeated occurrences
    of [B(M)] then share the native universe of [unit]. *)

(** 简写默认选最小对象宇宙，使各处 [B(M)] 共用 [unit] 的原生宇宙。 *)

Notation "'B(' M ')'" := (MonoidCat@{_ _ _ Set} M)
  (at level 0, format "B( M )")
  : cat_scope.

(** Identities extend the existing endomorphism semigroup to a monoid.
    This provides the reverse construction in particular for a specified
    singleton category, without storing composition a second time. *)

(** 恒等箭头将已有自态射半群扩展为幺半群；特别地，这给出指定单对象范畴的
    反向构造，不重复保存复合。 *)

Program Definition EndHasUnit (C : Cat) (X : @Ob C)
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

Definition EndMonoid (C : Cat) (X : @Ob C)
  : Monoid
  := MonoidOfSemigroup (EndSemigroup C X) (EndHasUnit C X).
