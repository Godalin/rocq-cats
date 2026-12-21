From Cats Require Export
  Cat.Comma.Core.
From Cats Require Import
  Cat.Arrow.Core
  Cat.CatCat.

(** * The Arrow Category as a Comma Category

    Identity/identity comma objects and arrows encode the same squares as
    [Arr]. We compare the categories by functors and natural isomorphisms,
    without identifying their record representations. *)

(** * 箭头范畴作为逗号范畴

    恒等／恒等逗号范畴与 [Arr] 编码相同方形；通过函子和自然同构比较，不等同
    两种记录表示。 *)

Program Definition CommaArrowF (C : Cat)
  : Fct ((@IdF C) ↓C IdF) (Arr C)
  := MakeFct
    {|fobj X :=
      {|arrow_dom := comma_left_ob X
      ; arrow_cod := comma_right_ob X
      ; arrow_map := comma_arrow X
      |}
    ; fmap X Y f :=
      {|ArrowHom_arrowSides :=
        {|arrow_top := comma_left f; arrow_bottom := comma_right f|}
      ; ArrowHom_isArrowHom := {|arrow_comm := symmetry (comma_comm f)|}
      |}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

(** Read an arrow-category square as an identity/identity comma square. *)

(** 将箭头范畴方形读作恒等／恒等逗号方形。 *)

Program Definition ArrowCommaF (C : Cat)
  : Fct (Arr C) ((@IdF C) ↓C IdF)
  := MakeFct
    {|fobj X :=
      {|comma_left_ob := arrow_dom X
      ; comma_right_ob := arrow_cod X
      ; comma_arrow := arrow_map X
      |}
    ; fmap X Y f :=
      {|CommaHom_commaSides :=
        {|comma_left := arrow_top f; comma_right := arrow_bottom f|}
      ; CommaHom_isCommaHom := {|comma_comm := symmetry (arrow_comm f)|}
      |}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

(** Identity side maps compare the comma round trip to its original object. *)

(** 恒等侧边比较逗号范畴中的往返对象与原对象。 *)

Program Definition CommaArrowRoundtripN (C : Cat)
  : (ArrowCommaF C ∘F CommaArrowF C) ⇒ IdF
  := MakeNat
    {|nt X :=
      {|CommaHom_commaSides := {|comma_left := id; comma_right := id|}
      ; CommaHom_isCommaHom := {|comma_comm := _|}
      |}
    |}
    {|nat_naturality := _|}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.
Next Obligation. split; cbn; rewrite comp_id_l, comp_id_r; reflexivity. Qed.

(** The reverse comparison keeps the same identity side maps. *)

(** 逆向比较使用同样的恒等侧边。 *)

Program Definition comma_arrow_inverse (C : Cat)
    (X : ((@IdF C) ↓C IdF))
  : Hom[(@IdF C) ↓C IdF] X
      ((ArrowCommaF C ∘F CommaArrowF C) X)
  :=
  {|CommaHom_commaSides := {|comma_left := id; comma_right := id|}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.

(** The comma round trip is naturally isomorphic to the identity. *)

(** 逗号范畴中的往返自然同构于恒等。 *)

Definition comma_arrow_roundtrip_iso (C : Cat)
  : (ArrowCommaF C ∘F CommaArrowF C) ≅N IdF.
Proof.
  exists (CommaArrowRoundtripN C). intros X.
  exists (comma_arrow_inverse C X). split; split; apply comp_id_l.
Defined.

(** Identity sides also compare the arrow-category round trip. *)

(** 恒等侧边也比较箭头范畴中的往返。 *)

Program Definition ArrowCommaRoundtripN (C : Cat)
  : (CommaArrowF C ∘F ArrowCommaF C) ⇒ IdF
  := MakeNat
    {|nt X :=
      {|ArrowHom_arrowSides := {|arrow_top := id; arrow_bottom := id|}
      ; ArrowHom_isArrowHom := {|arrow_comm := _|}
      |}
    |}
    {|nat_naturality := _|}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.
Next Obligation. split; cbn; rewrite comp_id_l, comp_id_r; reflexivity. Qed.

(** The reverse arrow-category comparison. *)

(** 箭头范畴中的逆向比较。 *)

Program Definition arrow_comma_inverse (C : Cat) (X : ArrowOb C)
  : Hom[Arr C] X ((CommaArrowF C ∘F ArrowCommaF C) X)
  :=
  {|ArrowHom_arrowSides := {|arrow_top := id; arrow_bottom := id|}
  ; ArrowHom_isArrowHom := {|arrow_comm := _|}
  |}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.

(** The arrow-category round trip is naturally isomorphic to the identity. *)

(** 箭头范畴中的往返自然同构于恒等。 *)

Definition arrow_comma_roundtrip_iso (C : Cat)
  : (CommaArrowF C ∘F ArrowCommaF C) ≅N IdF.
Proof.
  exists (ArrowCommaRoundtripN C). intros X.
  exists (arrow_comma_inverse C X). split; split; apply comp_id_l.
Defined.

(** The existing arrow category is equivalent to the identity comma category. *)

(** 已有箭头范畴等价于恒等逗号范畴。 *)

Definition comma_arrow_equiv (C : Cat)
  : ((@IdF C) ↓C IdF) ≃C Arr C
  := (CommaArrowF C; (ArrowCommaF C;
      (comma_arrow_roundtrip_iso C, arrow_comma_roundtrip_iso C))).
