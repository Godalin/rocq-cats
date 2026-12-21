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
  { arrow_dom : C
  ; arrow_cod : C
  ; arrow_map : Hom arrow_dom arrow_cod
  }.

Arguments arrow_dom {_} _.
Arguments arrow_cod {_} _.
Arguments arrow_map {_} _.

(** A candidate square selects a map on domains and one on codomains. *)

(** 候选方形选取定义域与余域上的两条侧边。 *)

Minks.Mixin ArrowSides {C : Cat} (A B : ArrowOb C)
  :=
  { arrow_top : Hom (arrow_dom A) (arrow_dom B)
  ; arrow_bottom : Hom (arrow_cod A) (arrow_cod B)
  }.

Arguments arrow_top {_ _ _} _.
Arguments arrow_bottom {_ _ _} _.

(** Commutativity is a property of those same sides. *)

(** 交换性是同一对侧边满足的性质。 *)

Minks.Mixin IsArrowHom {C : Cat} (A B : ArrowOb C)
  extends @ArrowSides C A B
  :=
  { arrow_comm
    : arrow_map B ∘ arrow_top arrowSides
      ≈ arrow_bottom arrowSides ∘ arrow_map A
  }.

Arguments arrow_comm {_ _ _ _} _.

(** An arrow morphism retains both the sides and their square witness. *)

(** 箭头范畴的态射保留两条侧边及其交换性见证。 *)

Minks.Struct ArrowHom {C : Cat} (A B : ArrowOb C)
  with  arrowSides : ArrowSides [C, A, B],
        isArrowHom : IsArrowHom [C, A, B, arrowSides].

Arguments MakeArrowHom {_ _ _} _ _.
Arguments ArrowHom_arrowSides {_ _ _} _.
Arguments ArrowHom_isArrowHom {_ _ _} _.

Coercion ArrowHom_arrowSides : ArrowHom >-> ArrowSides.
Coercion ArrowHom_isArrowHom : ArrowHom >-> IsArrowHom.

(** The identity arrow regarded as an object of the arrow category. *)

(** 将恒等箭头视为箭头范畴的对象。 *)

Program Definition IdentityArrow {C : Cat} (X : C)
  : ArrowOb C
  :=
  {|arrow_dom := X
  ; arrow_cod := X
  ; arrow_map := id
  |}.

(** Build a square from an identity arrow using the given commuting triangle. *)

(** 用给定交换三角形构造从恒等箭头出发的方形。 *)

Program Definition arrow_from_identity {C : Cat} (B : ArrowOb C) {X : C}
    (u : Hom X (arrow_cod B)) (v : Hom X (arrow_dom B))
    (H : arrow_map B ∘ v ≈ u)
  : ArrowHom (IdentityArrow X) B
  :=
  {|ArrowHom_arrowSides := {|arrow_top := v; arrow_bottom := u|}
  ; ArrowHom_isArrowHom := {|arrow_comm := _|}
  |}.
Next Obligation. rewrite comp_id_r. exact H. Qed.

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
  {|ArrowHom_arrowSides := {|arrow_top := id; arrow_bottom := id|}
  ; ArrowHom_isArrowHom := {|arrow_comm := _|}
  |}.
Next Obligation. rewrite comp_id_r, comp_id_l. reflexivity. Qed.

(** Compose the two sides of commuting squares. *)

(** 复合交换方形的两条侧边。 *)

Program Definition arrow_comp {C : Cat} {A B D : ArrowOb C}
    (g : ArrowHom B D) (f : ArrowHom A B)
  : ArrowHom A D
  :=
  {|ArrowHom_arrowSides :=
    {|arrow_top := arrow_top g ∘ arrow_top f
    ; arrow_bottom := arrow_bottom g ∘ arrow_bottom f
    |}
  ; ArrowHom_isArrowHom := {|arrow_comm := _|}
  |}.
Next Obligation.
  rewrite <- comp_assoc, (arrow_comm g), comp_assoc, (arrow_comm f),
    <- comp_assoc. reflexivity.
Qed.

Infix "∘Arr" := arrow_comp
  (at level 40, left associativity)
  : cat_scope.

(** The arrow category with equality on the two side maps. *)

(** 以两条侧边映射相等比较态射的箭头范畴。 *)

Program Definition Arr (C : Cat)
  : Cat
  := MakeCat (ArrowOb C)
    {|CatHomSet A B := MakeSetC (ArrowHom A B)
        {|set_equiv := ArrowHomEq
        ; set_equivalence := ArrowHomEq_Equivalence
        |}
    ; cat_id := arrow_id
    ; cat_comp A B D := arrow_comp
    |}.
Next Obligation.
  intros g g' [Ht Hb] f f' [Kt Kb]. split; apply comp_proper; assumption.
Qed.
Next Obligation. split; apply comp_id_r. Qed.
Next Obligation. split; apply comp_id_l. Qed.
Next Obligation. split; apply comp_assoc. Qed.

(** Take the domain object and the domain side of a square. *)

(** 取箭头的定义域及方形的定义域侧边。 *)

Program Definition ArrowDomF (C : Cat)
  : Fct (Arr C) C
  := MakeFct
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
  := MakeFct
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
  := MakeFct
    {|fobj X :=
      {|arrow_dom := F X
      ; arrow_cod := G X
      ; arrow_map := α X
      |}
    ; fmap X Y f :=
      {|ArrowHom_arrowSides :=
        {|arrow_top := fmap F f
        ; arrow_bottom := fmap G f
        |}
      ; ArrowHom_isArrowHom := {|arrow_comm := nat_naturality α f|}
      |}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g H. split.
  - exact (fmap_proper (IsFct := isFct F) f g H).
  - exact (fmap_proper (IsFct := isFct G) f g H).
Qed.
Next Obligation. split; cbn; apply fmap_id. Qed.
Next Obligation. split; cbn; apply fmap_comp. Qed.
