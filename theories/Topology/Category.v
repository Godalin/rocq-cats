From Cats.Topology Require Export Continuous.
From Cats Require Export Cat.Restricted.
From Cats.Set.Category Require Export Core.

(** * The Category of Topological Spaces

    Hom equality compares values in the target setoid.
    The forgetful functor retains the underlying respectful maps. *)

(** * 拓扑空间范畴

    态射相等逐点比较目标广集中的值。遗忘函子保留底层的保相等映射。 *)

#[program]
Definition TopRestriction@{u e m o +}
  : HomRestriction SetCat (TopSpace@{u e m o}) TopSpaceToSetC
  :=
  {|arrow := ContMap
  ; underlying := ContMapToFunS_resp
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition TopCat@{u e m o +}
  : Cat
  := RestrictedCat (TopRestriction@{u e m o _ _ _ _}).

Definition TopForgetF@{u e m o +}
  : Fct (TopCat@{u e m o _ _ _ _ _ _}) SetCat
  := RestrictedInclusionF TopRestriction.

(** Rewriting a continuous map in an application uses its
    projection to the underlying respectful map. *)

(** 改写函数应用中的连续映射时，使用到底层保相等映射的投影。 *)

#[global]
Instance cont_map_proper (X Y : TopSpace)
  : Proper (@HomEq TopCat X Y ==> [≈S])
      (ContMapToFunS_resp X Y)
  := fmap_proper (IsFct := isFct TopForgetF).
