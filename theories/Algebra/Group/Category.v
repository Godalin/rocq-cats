From Cats Require Export
  Algebra.Group.Core
  Algebra.Monoid.Category
  Cat.Groupoid.Core.

Local Open Scope algebra_scope.

(** * Groups as Single-Object Groupoids

    The one-object category of a group uses its stored
    inverses, even when other choices are in scope. *)

(** * 群的单对象群胚解释

    群的单对象范畴使用群中选定的逆，
    即使上下文中存在其他选择也保留这份逆。 *)

Global Program Instance MonoidOneObjCat_IsGpd
    (G : Group)
  : (MonoidOneObjCat G) ⦂ Gpd
  :=
  {|gpd_iso X Y (g : G) :=
      (g⁻¹; (mul_inv_l g, mul_inv_r g))
  |}.

(** Bundle the original one-object category and its inverses.
    Keep the specified equality and the original operation. *)

(** 将原单对象范畴与其群逆打包，保留指定广集相等，不另存运算。 *)

Definition GroupGpd (G : Group)
  : Gpd
  := MakeGpd B(G) _.

(** Endomorphisms at any specified object of a groupoid form a
    group. Project both laws directly so their
    chosen witnesses still compute. *)

(** 群胚任意指定对象处的自态射构成群。直接投影两条逆律，保留所选见证的
    计算行为。 *)

Global Program Instance EndMonoid_HasInv
    (C : Cat) `{HC : !IsGpd C} (X : C)
  : HasInv (EndMonoid C X)
  :=
  {|inv f := gpd_inv f
  ; isInv :=
    {|mul_inv_l f := fst (gpd_iso f).2
    ; mul_inv_r f := snd (gpd_iso f).2
    |}
  |}.

(** The endomorphism group uses this exact monoid and extension. *)

(** 现有自态射群读取恰好该幺半群及扩充。 *)

Definition EndGroup (C : Cat) `{HC : !IsGpd C}
    (X : C)
  : Group
  := GroupOfMonoid (EndMonoid C X) _.
