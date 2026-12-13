From Cats Require Import
  Cat.Core
  Cat.Functor.Core.

Declare Scope bicat_scope.
Delimit Scope bicat_scope with bicat.
Local Open Scope bicat_scope.

Reserved Notation "X '→₁' Y"
  (at level 50, no associativity).
Reserved Notation "f '⇒₂' g"
  (at level 50, no associativity).

(** * Bicategories

    Each hom-category supplies vertical composition. A bifunctor supplies
    horizontal composition and interchange. The associator and unitors
    share this bifunctor. Only the triangle needs both choices. *)

(** * 双范畴

    每个 Hom 范畴提供垂直复合，双函子提供水平复合与交换律。结合子和两个
    单位子共享这一双函子，只有三角形需要同时使用两份选择。 *)

(** A family of ordinary categories on fixed object indices. The sizes of
    objects, one-cells, two-cells and equality witnesses are independent. *)

(** 在固定对象指标上给出一族普通范畴。对象、一胞、二胞及相等见证大小独立。 *)

Minks.Mixin HasHomCat@{o h t p +} (O : Type@{o})
  :=
  { HomCat : O → O → Cat@{h t p _ _}
  ; Cell1 (X Y : O) : Type@{h} := HomCat X Y
    where "X '→₁' Y" := (Cell1 X Y)
      : bicat_scope
  ; Cell2 {X Y : O} (f g : X →₁ Y) := Hom[HomCat X Y] f g
    where "f '⇒₂' g" := (Cell2 f g)
      : bicat_scope
  ; Cell2Eq {X Y} {f g : X →₁ Y} (α β : f ⇒₂ g)
    := @HomEq (HomCat X Y) f g α β
  ; id2 {X Y} (f : X →₁ Y) : f ⇒₂ f := id
  ; comp2_v {X Y} {f g h : X →₁ Y} (β : g ⇒₂ h) (α : f ⇒₂ g)
    : f ⇒₂ h := β ∘ α
  }.

Notation "X '→₁' Y" := (Cell1 X Y)
  : bicat_scope.
Notation "f '⇒₂' g" := (Cell2 f g)
  : bicat_scope.

(** A single bifunctor fixes composition of one-cells and both actions
    on two-cells, before any choice of identity one-cells. *)

(** 单个双函子固定一胞复合与二胞的两个方向的作用，无需先选恒等一胞。 *)

Minks.Mixin HasHorizontal (O : Type)
  extends HasHomCat O
  :=
  { comp1F (X Y Z : O) : Fct (HomCat Y Z ×C HomCat X Y) (HomCat X Z)
  ; comp1 {X Y Z} (g : Y →₁ Z) (f : X →₁ Y) : X →₁ Z
    := comp1F X Y Z (g, f)
  ; comp2_h {X Y Z} {g g' : Y →₁ Z} {f f' : X →₁ Y}
      (β : g ⇒₂ g') (α : f ⇒₂ f')
    : comp1 g f ⇒₂ comp1 g' f'
    := fmap (comp1F X Y Z) (X := (g, f)) (Y := (g', f')) (β, α)
  }.

Infix "≈₂" := Cell2Eq
  (at level 70, no associativity)
  : bicat_scope.
Infix "∘₁" := comp1
  (at level 40, left associativity)
  : bicat_scope.
Infix "∘₂" := comp2_v
  (at level 49, right associativity)
  : bicat_scope.
Infix "⋆" := comp2_h
  (at level 48, left associativity)
  : bicat_scope.
Notation "'𝟙₂' f" := (id2 f)
  (at level 35)
  : bicat_scope.

(** An invertible natural associator satisfies the pentagon independently
    of any unit. *)

(** 可逆自然结合子独立满足五边形律，不依赖单位。 *)

Minks.Mixin HasBicatAssoc (O : Type)
  extends HasHorizontal O
  :=
  { associator {W X Y Z : O} (h : Y →₁ Z) (g : X →₁ Y) (f : W →₁ X)
    : (h ∘₁ g) ∘₁ f ⇒₂ h ∘₁ (g ∘₁ f)
  ; associator_iso {W X Y Z} (h : Y →₁ Z) (g : X →₁ Y) (f : W →₁ X)
    : is_iso (associator h g f)
  ; associator_naturality {W X Y Z}
      {h h' : Y →₁ Z} {g g' : X →₁ Y} {f f' : W →₁ X}
      (γ : h ⇒₂ h') (β : g ⇒₂ g') (α : f ⇒₂ f')
    : associator h' g' f' ∘₂ ((γ ⋆ β) ⋆ α)
      ≈₂ (γ ⋆ (β ⋆ α)) ∘₂ associator h g f
  ; bicat_pentagon {V W X Y Z} (k : Y →₁ Z) (h : X →₁ Y)
      (g : W →₁ X) (f : V →₁ W)
    : associator k h (g ∘₁ f) ∘₂ associator (k ∘₁ h) g f
      ≈₂ (𝟙₂ k ⋆ associator h g f) ∘₂ associator k (h ∘₁ g) f
        ∘₂ (associator k h g ⋆ 𝟙₂ f)
  }.

(** Identity one-cells and their two natural unit isomorphisms. *)

(** 恒等一胞及其左右自然单位同构。 *)

Minks.Mixin HasBicatUnitors (O : Type)
  extends HasHorizontal O
  :=
  { id1 (X : O) : X →₁ X
  ; unitor_l {X Y : O} (f : X →₁ Y) : id1 Y ∘₁ f ⇒₂ f
  ; unitor_l_iso {X Y} (f : X →₁ Y) : is_iso (unitor_l f)
  ; unitor_r {X Y : O} (f : X →₁ Y) : f ∘₁ id1 X ⇒₂ f
  ; unitor_r_iso {X Y} (f : X →₁ Y) : is_iso (unitor_r f)
  ; unitor_l_naturality {X Y} {f g : X →₁ Y} (α : f ⇒₂ g)
    : unitor_l g ∘₂ (𝟙₂ (id1 Y) ⋆ α) ≈₂ α ∘₂ unitor_l f
  ; unitor_r_naturality {X Y} {f g : X →₁ Y} (α : f ⇒₂ g)
    : unitor_r g ∘₂ (α ⋆ 𝟙₂ (id1 X)) ≈₂ α ∘₂ unitor_r f
  }.

Notation "'𝟙₁' X" := (id1 X)
  (at level 35)
  : bicat_scope.

(** The triangle relates the two choices above the same composition. *)

(** 三角形律联系同一复合上的两份选择。 *)

Minks.Mixin IsBicat (O : Type)
  extends HasBicatAssoc O, HasBicatUnitors O
  :=
  { bicat_triangle {X Y Z} (g : Y →₁ Z) (f : X →₁ Y)
    : (𝟙₂ g ⋆ unitor_l f) ∘₂ associator g (𝟙₁ Y) f
      ≈₂ unitor_r g ⋆ 𝟙₂ f
  }.

(** A semibicategory has associative horizontal composition up to
    coherent isomorphism. No identity one-cells are needed. *)

(** 半双范畴的水平复合在相干同构意义下结合，无需恒等一胞。 *)

Minks.Struct Semibicat
  over carrier : Type
  with  hasHomCat : HasHomCat,
        hasHorizontal : HasHorizontal,
        hasBicatAssoc : HasBicatAssoc.

(** Add the identity one-cells, unitors and triangle over the same
    composition bifunctor. *)

(** 在同一复合双函子上加入恒等一胞、单位子和三角形律。 *)

Minks.Struct Bicat
  extends Semibicat
  with  hasBicatUnitors : HasBicatUnitors,
        isBicat : IsBicat.

(** ** Vertical laws in each hom-category *)

(** ** 各 Hom 范畴中的垂直复合律 *)

Section Vertical.
Context {K : Type}
  `{HC : !HasHomCat K}.

(** [Cell2Eq] is an equivalence relation. *)

(** [Cell2Eq] 是等价关系。 *)

Global Instance Cell2Eq_Equivalence
    {X Y : K} {f g : X →₁ Y}
  : Equivalence (@Cell2Eq K _ X Y f g).
Proof.
  exact (@HomEq_Equivalence (HomCat X Y) f g).
Qed.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance comp2_v_proper
    {X Y : K} {f g h : X →₁ Y}
  : Proper (Cell2Eq ==> Cell2Eq ==> Cell2Eq)
      (@comp2_v K _ X Y f g h).
Proof. exact (@comp_proper (HomCat X Y) f g h). Qed.

(** An identity two-cell is a left unit for vertical composition. *)

(** 恒等二胞是垂直复合的左单位。 *)

Theorem comp2_v_id_l {X Y : K}
    {f g : X →₁ Y} (α : f ⇒₂ g)
  : 𝟙₂ g ∘₂ α ≈₂ α.
Proof. exact (comp_id_l α). Qed.

(** An identity two-cell is a right unit for vertical composition. *)

(** 恒等二胞是垂直复合的右单位。 *)

Theorem comp2_v_id_r {X Y : K}
    {f g : X →₁ Y} (α : f ⇒₂ g)
  : α ∘₂ 𝟙₂ f ≈₂ α.
Proof. exact (comp_id_r α). Qed.

(** Vertical composition of two-cells is associative. *)

(** 二胞的垂直复合满足结合律。 *)

Theorem comp2_v_assoc {X Y : K}
    {f g h k : X →₁ Y}
    (γ : h ⇒₂ k) (β : g ⇒₂ h) (α : f ⇒₂ g)
  : (γ ∘₂ β) ∘₂ α ≈₂ γ ∘₂ β ∘₂ α.
Proof. exact (comp_assoc γ β α). Qed.

End Vertical.

(** ** Horizontal laws for a fixed composition bifunctor *)

(** ** 固定复合双函子上的水平复合律 *)

Section Horizontal.
Context {K : Type}
  `{HC : !HasHomCat K}
  `{HZ : !@HasHorizontal K HC}.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance comp2_h_proper {X Y Z : K}
    {g g' : Y →₁ Z} {f f' : X →₁ Y}
  : Proper (Cell2Eq ==> Cell2Eq ==> Cell2Eq)
      (@comp2_h K _ _ X Y Z g g' f f').
Proof.
  intros β β' Hβ α α' Hα.
  exact (@fmap_proper _ _ _ _ (isFct (comp1F X Y Z))
    (g, f) (g', f') (β, α) (β', α') (Hβ, Hα)).
Qed.

(** Horizontal composition of identity two-cells is the composite's identity. *)

(** 恒等二胞的水平复合是复合一胞的恒等二胞。 *)

Theorem comp2_h_id {X Y Z : K}
    (g : Y →₁ Z) (f : X →₁ Y)
  : 𝟙₂ g ⋆ 𝟙₂ f ≈₂ 𝟙₂ (g ∘₁ f).
Proof.
  exact (@fmap_id _ _ _ _ (isFct (comp1F X Y Z)) (g, f)).
Qed.

(** Horizontal composition commutes with vertical composition of two-cell
    pairs. *)

(** 水平复合与二胞对的垂直复合交换。 *)

Theorem comp2_interchange {X Y Z : K}
    {g0 g1 g2 : Y →₁ Z} {f0 f1 f2 : X →₁ Y}
    (β2 : g1 ⇒₂ g2) (β1 : g0 ⇒₂ g1)
    (α2 : f1 ⇒₂ f2) (α1 : f0 ⇒₂ f1)
  : (β2 ∘₂ β1) ⋆ (α2 ∘₂ α1) ≈₂ β2 ⋆ α2 ∘₂ β1 ⋆ α1.
Proof.
  exact (@fmap_comp _ _ _ _ (isFct (comp1F X Y Z))
    (g0, f0) (g1, f1) (g2, f2) (β2, α2) (β1, α1)).
Qed.

(** Compose a two-cell horizontally with the identity on a fixed left
    one-cell. *)

(** 将二胞与固定左侧一胞的恒等二胞水平复合。 *)

Definition whisker_l {X Y Z : K}
    (g : Y →₁ Z) {f f' : X →₁ Y} (α : f ⇒₂ f')
  := 𝟙₂ g ⋆ α.

(** Compose a two-cell horizontally with the identity on a fixed right
    one-cell. *)

(** 将二胞与固定右侧一胞的恒等二胞水平复合。 *)

Definition whisker_r {X Y Z : K}
    {g g' : Y →₁ Z} (β : g ⇒₂ g') (f : X →₁ Y)
  := β ⋆ 𝟙₂ f.

Local Infix "◁" := whisker_l
  (at level 40, left associativity)
  : bicat_scope.
Local Infix "▷" := whisker_r
  (at level 40, left associativity)
  : bicat_scope.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance whisker_l_proper
    {X Y Z : K} (g : Y →₁ Z) {f f' : X →₁ Y}
  : Proper (Cell2Eq ==> Cell2Eq)
      (@whisker_l X Y Z g f f').
Proof.
  intros α β H. apply comp2_h_proper;
    [reflexivity | exact H].
Qed.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance whisker_r_proper
    {X Y Z : K} {g g' : Y →₁ Z} (f : X →₁ Y)
  : Proper (Cell2Eq ==> Cell2Eq) (λ β : g ⇒₂ g', β ▷ f).
Proof.
  intros α β H. apply comp2_h_proper;
    [exact H | reflexivity].
Qed.

(** Compatibility with identities for [whisker_l]. *)

(** [whisker_l] 与恒等的相容性。 *)

Theorem whisker_l_id {X Y Z : K}
    (g : Y →₁ Z) (f : X →₁ Y)
  : g ◁ 𝟙₂ f ≈₂ 𝟙₂ (g ∘₁ f).
Proof. apply comp2_h_id. Qed.

(** Compatibility with identities for [whisker_r]. *)

(** [whisker_r] 与恒等的相容性。 *)

Theorem whisker_r_id {X Y Z : K}
    (g : Y →₁ Z) (f : X →₁ Y)
  : 𝟙₂ g ▷ f ≈₂ 𝟙₂ (g ∘₁ f).
Proof. apply comp2_h_id. Qed.

(** Compatibility with composition for [whisker_l]. *)

(** [whisker_l] 与复合的相容性。 *)

Theorem whisker_l_comp {X Y Z : K}
    (g : Y →₁ Z) {f0 f1 f2 : X →₁ Y}
    (β : f1 ⇒₂ f2) (α : f0 ⇒₂ f1)
  : g ◁ (β ∘₂ α) ≈₂ g ◁ β ∘₂ g ◁ α.
Proof.
  transitivity ((𝟙₂ g ∘₂ 𝟙₂ g) ⋆ (β ∘₂ α)).
  - apply comp2_h_proper;
      [symmetry; apply comp2_v_id_l | reflexivity].
  - apply comp2_interchange.
Qed.

(** Compatibility with composition for [whisker_r]. *)

(** [whisker_r] 与复合的相容性。 *)

Theorem whisker_r_comp {X Y Z : K}
    {g0 g1 g2 : Y →₁ Z}
    (β : g1 ⇒₂ g2) (α : g0 ⇒₂ g1) (f : X →₁ Y)
  : (β ∘₂ α) ▷ f ≈₂ β ▷ f ∘₂ α ▷ f.
Proof.
  transitivity ((β ∘₂ α) ⋆ (𝟙₂ f ∘₂ 𝟙₂ f)).
  - apply comp2_h_proper;
      [reflexivity | symmetry; apply comp2_v_id_l].
  - apply comp2_interchange.
Qed.

End Horizontal.

Infix "◁" := whisker_l
  (at level 40, left associativity)
  : bicat_scope.
Infix "▷" := whisker_r
  (at level 40, left associativity)
  : bicat_scope.
