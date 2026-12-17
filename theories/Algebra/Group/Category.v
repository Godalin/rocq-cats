From Cats Require Export
  Algebra.Group.Core
  Algebra.Monoid.Category
  Cat.Groupoid.Core.

Local Open Scope algebra_scope.

(** * Groups as Single-Object Groupoids

    Reuse the monoid category, selecting inverses as arrow inverses.
    Enable the resulting groupoid structure explicitly. *)

(** * 群的单对象群胚解释

    复用幺半群范畴，以群逆作为箭头的逆，所得群胚结构须显式启用。 *)

Program Definition MonoidOneObjCat_IsGpd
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
  := MakeGpd B(G) (MonoidOneObjCat_IsGpd G).

(** Endomorphisms at any specified object of a groupoid form a
    group. Project both laws directly so their
    chosen witnesses still compute. *)

(** 群胚任意指定对象处的自态射构成群。直接投影两条逆律，保留所选见证的
    计算行为。 *)

Program Definition EndHasInverse (C : Cat)
    `{HC : !IsGpd C} (X : C)
  : HasInverse (EndMonoid C X)
  :=
  {|inv f := gpd_inv f
  ; isInverse :=
    {|mul_inv_l f := fst (gpd_iso f).2
    ; mul_inv_r f := snd (gpd_iso f).2
    |}
  |}.

(** The endomorphism group uses this exact monoid and extension. *)

(** 现有自态射群读取恰好该幺半群及扩充。 *)

Definition EndGroup (C : Cat) `{HC : !IsGpd C}
    (X : C)
  : Group
  := GroupOfMonoid (EndMonoid C X) (EndHasInverse C X).
