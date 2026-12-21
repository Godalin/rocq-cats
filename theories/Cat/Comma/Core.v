From Cats Require Export
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.

(** * Comma Categories

    Two functors into a common category determine commuting squares.
    Equality compares the two side maps, retaining the square witness as
    data. The three categories keep their own native hom universes. *)

(** * 逗号范畴

    两个取值于同一范畴的函子确定交换方形。相等比较两条侧边，方形见证仍作为
    数据保留；三个范畴各自保留原有 Hom 宇宙。 *)

Section CommaData.
Context {A B C : Cat} (F : Fct A C) (G : Fct B C).

(** An arrow from an [F]-image to a [G]-image. Neither endpoint is forgotten. *)

(** 从 [F] 的像到 [G] 的像的箭头，两个端点均保留。 *)

Record CommaOb
  :=
  { comma_left_ob : A
  ; comma_right_ob : B
  ; comma_arrow : Hom (F comma_left_ob) (G comma_right_ob)
  }.

(** Keep both original side maps, even when [F] or [G] is not faithful. *)

(** 即使 [F] 或 [G] 不忠实，也保留两条原始侧边。 *)

Minks.Mixin CommaSides (X Y : CommaOb)
  :=
  { comma_left : Hom (comma_left_ob X) (comma_left_ob Y)
  ; comma_right : Hom (comma_right_ob X) (comma_right_ob Y)
  }.

Arguments comma_left {_ _} _.
Arguments comma_right {_ _} _.

(** The images of the selected maps form a commuting square in [C]. *)

(** 所选映射的像在 [C] 中构成交换方形。 *)

Minks.Mixin IsCommaHom (X Y : CommaOb)
  extends CommaSides X Y
  :=
  { comma_comm
    : fmap G (comma_right commaSides) ∘ comma_arrow X
      ≈ comma_arrow Y ∘ fmap F (comma_left commaSides)
  }.

Arguments comma_comm {_ _ _} _.

(** A comma morphism bundles the sides with their commutativity witness. *)

(** 逗号范畴的态射将两条侧边与交换性见证打包。 *)

Minks.Struct CommaHom (X Y : CommaOb)
  with  commaSides : CommaSides [X, Y],
        isCommaHom : IsCommaHom [X, Y, commaSides].

Arguments MakeCommaHom {_ _} _ _.
Arguments CommaHom_commaSides {_ _} _.
Arguments CommaHom_isCommaHom {_ _} _.

Coercion CommaHom_commaSides : CommaHom >-> CommaSides.
Coercion CommaHom_isCommaHom : CommaHom >-> IsCommaHom.

(** Componentwise hom equality does not compare commutativity witnesses. *)

(** 逐分量 Hom 相等不比较交换性见证。 *)

Definition CommaHomEq {X Y : CommaOb} (f g : CommaHom X Y)
  : Type
  := comma_left f ≈ comma_left g ∧ comma_right f ≈ comma_right g.

(** The side-map equalities give reflexivity, symmetry and transitivity. *)

(** 两条侧边的相等给出自反性、对称性和传递性。 *)

Global Instance CommaHomEq_Equivalence {X Y : CommaOb}
  : Equivalence (@CommaHomEq X Y).
Proof.
  split.
  - intros f. split; reflexivity.
  - intros f g [Hl Hr]. split; symmetry; assumption.
  - intros f g h [Hl Hr] [Kl Kr]. split; etransitivity; eassumption.
Defined.

(** The canonical hom-set retains squares and compares their side maps. *)

(** 典范 Hom 广集保留方形，并比较两条侧边。 *)

Program Definition CommaHomS_HasEquiv (X Y : CommaOb)
  : HasEquiv (CommaHom X Y)
  :=
  {|set_equiv := CommaHomEq
  ; set_equivalence := CommaHomEq_Equivalence
  |}.

(** Pack the selected equality as [CommaHomS]. *)

(** 用选定的相等关系打包广集 [CommaHomS]。 *)

Canonical CommaHomS (X Y : CommaOb)
  : SetC
  := MakeSetC (CommaHom X Y) (CommaHomS_HasEquiv X Y).

(** Identity side maps form a commuting square by the functor identity laws. *)

(** 由函子恒等律，恒等侧边构成交换方形。 *)

Program Definition comma_id (X : CommaOb)
  : CommaHom X X
  :=
  {|CommaHom_commaSides := {|comma_left := id; comma_right := id|}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation.
  rewrite !fmap_id, comp_id_l, comp_id_r. reflexivity.
Qed.

(** Paste two squares; only functoriality and associativity are needed. *)

(** 粘合两个方形，只使用函子性与结合律。 *)

Program Definition comma_comp {X Y Z : CommaOb}
    (g : CommaHom Y Z) (f : CommaHom X Y)
  : CommaHom X Z
  :=
  {|CommaHom_commaSides :=
    {|comma_left := comma_left g ∘ comma_left f
    ; comma_right := comma_right g ∘ comma_right f
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation.
  rewrite !fmap_comp.
  rewrite comp_assoc, (comma_comm f), <- comp_assoc,
    (comma_comm g), comp_assoc. reflexivity.
Qed.

End CommaData.

Arguments comma_left_ob {_ _ _ _ _} _.
Arguments comma_right_ob {_ _ _ _ _} _.
Arguments comma_arrow {_ _ _ _ _} _.
Arguments CommaHom {_ _ _ _ _} _ _.
Arguments comma_left {_ _ _ _ _ _ _} _.
Arguments comma_right {_ _ _ _ _ _ _} _.
Arguments comma_comm {_ _ _ _ _ _ _ _} _.
Arguments MakeCommaHom {_ _ _ _ _ _ _} _ _.
Arguments CommaHomEq {_ _ _ _ _ _ _} _ _.
Arguments CommaHomS {_ _ _ _ _} _ _.
Arguments comma_id {_ _ _ _ _} _.
Arguments comma_comp {_ _ _ _ _ _ _ _} _ _.

(** The comma construction is a category with componentwise equations. *)

(** 逗号构造以逐分量方程组成范畴。 *)

Program Definition Comma {A B C : Cat} (F : Fct A C) (G : Fct B C)
  : Cat
  := MakeCat (CommaOb F G)
    {|CatHomSet := CommaHomS
    ; cat_id := comma_id
    ; cat_comp _ _ _ := comma_comp
    |}.
Next Obligation.
  intros g g' [Hl Hr] f f' [Kl Kr]. split; apply comp_proper; assumption.
Qed.
Next Obligation. split; apply comp_id_r. Qed.
Next Obligation. split; apply comp_id_l. Qed.
Next Obligation. split; apply comp_assoc. Qed.

Infix "↓C" := Comma
  (at level 40, no associativity)
  : cat_scope.

(** Projection to the left endpoint category. *)

(** 投影到左端点范畴。 *)

Program Definition CommaLeftF {A B C : Cat}
    (F : Fct A C) (G : Fct B C)
  : Fct (F ↓C G) A
  := MakeFct
    {|fobj := comma_left_ob
    ; fmap X Y := comma_left
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact (fst H). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Projection to the right endpoint category. *)

(** 投影到右端点范畴。 *)

Program Definition CommaRightF {A B C : Cat}
    (F : Fct A C) (G : Fct B C)
  : Fct (F ↓C G) B
  := MakeFct
    {|fobj := comma_right_ob
    ; fmap X Y := comma_right
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact (snd H). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** The stored arrows are a natural transformation between the projections. *)

(** 所保存箭头构成两个投影之间的自然变换。 *)

Program Definition CommaSquareN {A B C : Cat}
    (F : Fct A C) (G : Fct B C)
  : (F ∘F CommaLeftF F G) ⇒ (G ∘F CommaRightF F G)
  := MakeNat {|nt := comma_arrow|} {|nat_naturality := _|}.
Next Obligation. symmetry. exact (comma_comm f). Qed.
