From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.

(** * Arrow Categories

    Morphisms retain commuting squares. Their equality compares the two maps,
    without comparing the commutativity witnesses. *)

(** * 箭头范畴

    态射保留交换方形；相等比较两条边，不比较交换性见证。 *)

Record ArrowOb (C : Cat)
  :=
  { arrow_dom : @Ob C
  ; arrow_cod : @Ob C
  ; arrow_map : Hom arrow_dom arrow_cod
  }.

Arguments arrow_dom {_} _.
Arguments arrow_cod {_} _.
Arguments arrow_map {_} _.

(** A commuting square between two arrows. *)

(** 两条箭头之间的交换方形。 *)

Record ArrowHom {C : Cat} (A B : ArrowOb C)
  :=
  { arrow_top : Hom (arrow_dom A) (arrow_dom B)
  ; arrow_bottom : Hom (arrow_cod A) (arrow_cod B)
  ; arrow_comm : arrow_map B ∘ arrow_top ≈ arrow_bottom ∘ arrow_map A
  }.

Arguments arrow_top {_ _ _} _.
Arguments arrow_bottom {_ _ _} _.
Arguments arrow_comm {_ _ _} _.

(** The identity arrow regarded as an object of the arrow category. *)

(** 将恒等箭头视为箭头范畴的对象。 *)

Program Definition IdentityArrow {C : Cat} (X : @Ob C)
  : ArrowOb C
  :=
  {|arrow_dom := X
  ; arrow_cod := X
  ; arrow_map := id
  |}.

(** Build a square from an identity arrow using the given commuting triangle. *)

(** 用给定交换三角形构造从恒等箭头出发的方形。 *)

Program Definition arrow_from_identity {C : Cat} (B : ArrowOb C) {X : @Ob C}
    (u : Hom X (arrow_cod B)) (v : Hom X (arrow_dom B))
    (H : arrow_map B ∘ v ≈ u)
  : ArrowHom (IdentityArrow X) B
  :=
  {|arrow_top := v
  ; arrow_bottom := u
  |}.
Next Obligation. rewrite comp_id_r. exact H. Defined.

(** Componentwise equality of the two sides of a commuting square. *)

(** 交换方形两条侧边的逐分量相等。 *)

Definition ArrowHomEq {C : Cat} {A B : ArrowOb C} (f g : ArrowHom A B)
  := arrow_top f ≈ arrow_top g ∧ arrow_bottom f ≈ arrow_bottom g.

Infix "≈Arr" := ArrowHomEq
  (at level 70, no associativity)
  : cat_scope.

(** [ArrowHomEq] is an equivalence relation. *)

(** [ArrowHomEq] 是等价关系。 *)

Global Instance ArrowHomEq_Equivalence {C : Cat} {A B : ArrowOb C}
  : Equivalence (@ArrowHomEq C A B).
Proof.
  split.
  - intros f. split; reflexivity.
  - intros f g [Ht Hb]. split; symmetry; assumption.
  - intros f g h [Ht Hb] [Kt Kb]. split.
    + transitivity (arrow_top g); assumption.
    + transitivity (arrow_bottom g); assumption.
Defined.

(** The identity commuting square on an arrow. *)

(** 箭头上的恒等交换方形。 *)

Program Definition arrow_id {C : Cat} (A : ArrowOb C)
  : ArrowHom A A
  :=
  {|arrow_top := id
  ; arrow_bottom := id
  |}.
Next Obligation. rewrite comp_id_r, comp_id_l. reflexivity. Defined.

(** Compose the two sides of commuting squares. *)

(** 复合交换方形的两条侧边。 *)

Program Definition arrow_comp {C : Cat} {A B D : ArrowOb C}
    (g : ArrowHom B D) (f : ArrowHom A B)
  : ArrowHom A D
  :=
  {|arrow_top := arrow_top g ∘ arrow_top f
  ; arrow_bottom := arrow_bottom g ∘ arrow_bottom f
  |}.
Next Obligation.
  rewrite <- comp_assoc, (arrow_comm g), comp_assoc, (arrow_comm f),
    <- comp_assoc. reflexivity.
Defined.

Infix "∘Arr" := arrow_comp (at level 40, left associativity) : cat_scope.

(** The arrow category with equality on the two side maps. *)

(** 以两条侧边映射相等比较态射的箭头范畴。 *)

Program Definition Arr (C : Cat)
  : Cat
  :=
  {|Ob := ArrowOb C
  ; HomSet A B :=
      {|carrier := ArrowHom A B
      ; carrier_equiv := ArrowHomEq
      ; carrier_setoid := ArrowHomEq_Equivalence
      |}
  ; id := arrow_id
  ; comp A B D := arrow_comp
  |}.
Next Obligation.
  intros g g' [Ht Hb] f f' [Kt Kb]. split; apply comp_proper; assumption.
Defined.
Next Obligation. split; apply comp_id_r. Defined.
Next Obligation. split; apply comp_id_l. Defined.
Next Obligation. split; apply comp_assoc. Defined.

(** Take the domain object and the domain side of a square. *)

(** 取箭头的定义域及方形的定义域侧边。 *)

Program Definition ArrowDomF (C : Cat)
  : Fct (Arr C) C
  :=
  {|fobj := arrow_dom
  ; fmap A B := arrow_top
  ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
  |}.
Next Obligation. intros f g H. exact (fst H). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Take the codomain object and the codomain side of a square. *)

(** 取箭头的余域及方形的余域侧边。 *)

Program Definition ArrowCodF (C : Cat)
  : Fct (Arr C) C
  :=
  {|fobj := arrow_cod
  ; fmap A B := arrow_bottom
  ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
  |}.
Next Obligation. intros f g H. exact (snd H). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** A natural transformation is a functor into the arrow category. *)

(** 自然变换可组织为取值于箭头范畴的函子。 *)

Program Definition NatArrowF {C D : Cat} {F G : Fct C D} (α : F ⇒ G)
  : Fct C (Arr D)
  :=
  {|fobj X :=
     {|arrow_dom := F X
     ; arrow_cod := G X
     ; arrow_map := α X
     |}
  ; fmap X Y f :=
      {|arrow_top := fmap F f
      ; arrow_bottom := fmap G f
      ; arrow_comm := nat_naturality α f
      |}
  ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
  |}.
Next Obligation.
  intros f g H. exact (@fmap_proper _ _ _ _ (@isFct C D F) X Y f g H,
    @fmap_proper _ _ _ _ (@isFct C D G) X Y f g H).
Qed.
Next Obligation. exact (@fmap_id _ _ _ _ (@isFct C D F) X, @fmap_id _ _ _ _ (@isFct C D G) X). Qed.
Next Obligation.
  exact (@fmap_comp _ _ _ _ (@isFct C D F) X Y Z f g, @fmap_comp _ _ _ _ (@isFct C D G) X Y Z f g).
Qed.
