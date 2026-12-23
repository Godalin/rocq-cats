From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Fibration
  Cat.Natural
  Cat.Comprehension.
From Cats.Set.Category Require Import Core.

(** * Elements of a Setoid-Valued Presheaf

    Fix a presheaf [P] on [C]. An arrow retains a base map and a witness
    that its source element is the restriction of its target. Equality
    compares base maps, without identifying element-equality witnesses. *)

(** * 广集值预层的元素

    固定 [C] 上的预层 [P]。态射保留基底映射及源元素等于目标限制的见证；
    相等比较基底映射，不等同元素相等见证。 *)

(** A base object with an element of its presheaf value. *)

(** 基底对象及其预层值中的元素。 *)

Definition PshElement {C : Cat} (P : Fct (C^op) SetCat)
  := ∃ Γ : C, P Γ.

(** A base arrow preserves the elements when restriction takes the
    target element to the source element in the specified equality. *)

(** 若沿基底箭头限制目标元素得到的值与源元素按指定相等关系相等，
    则该箭头保持元素。 *)

Minks.Mixin IsElementMap {C : Cat} (P : Fct (C^op) SetCat)
    (X Y : PshElement P) (f : Hom X.1 Y.1)
  :=
  { element_map_eq : X.2 ≈S fmap P f Y.2
  }.

(** The bundled map retains the chosen witness and coerces to its base arrow. *)

(** 打包的映射保留选定见证，并可强制转换为其基底箭头。 *)

Minks.Struct ElementMap {C : Cat} (P : Fct (C^op) SetCat)
    (X Y : PshElement P)
  over  elementMap : @Hom C X.1 Y.1
  with  isElementMap : IsElementMap [C, P, X, Y, elementMap].

Arguments MakeElementMap {_ _ _ _} _ _.
Arguments ElementMapToHom {_ _ _ _} _.
Arguments ElementMap_isElementMap {_ _ _ _} _.
Arguments element_map_eq {_ _ _ _ _} _.

Coercion ElementMap_isElementMap : ElementMap >-> IsElementMap.

(** ** The Category of Elements

    Fix a presheaf and construct its projection and cartesian lifts. *)

(** ** 元素范畴

    固定一个预层，构造其投影和笛卡尔提升。 *)

Section Elements.

Context {C : Cat} (P : Fct (C^op) SetCat).

(** Equality compares the supplied base maps. *)

(** 相等比较给定的基底映射。 *)

Definition ElementMapEq {X Y : PshElement P} (f g : ElementMap P X Y)
  := ElementMapToHom f ≈ ElementMapToHom g.

(** The inherited base equality is an equivalence relation. *)

(** 继承的基底相等构成等价关系。 *)

Global Instance ElementMapEq_Equivalence {X Y : PshElement P}
  : Equivalence (@ElementMapEq X Y).
Proof.
  split; unfold ElementMapEq.
  - intros f. reflexivity.
  - intros f g H. symmetry. exact H.
  - intros f g h H K. transitivity (ElementMapToHom g); assumption.
Qed.

(** Identity uses the presheaf identity law. *)

(** 恒等使用预层的恒等律。 *)

Program Definition element_map_id (X : PshElement P)
  : ElementMap P X X
  := MakeElementMap id {|element_map_eq := _|}.
Next Obligation. exact (symmetry (fmap_id (IsFct := isFct P) X.2)). Qed.

(** Composition uses restriction respectfulness and the presheaf law. *)

(** 复合使用限制的尊重性及预层函子律。 *)

Program Definition element_map_comp {X Y Z : PshElement P}
    (g : ElementMap P Y Z) (f : ElementMap P X Y)
  : ElementMap P X Z
  := MakeElementMap (g ∘ f) {|element_map_eq := _|}.
Next Obligation.
  transitivity (fmap P f Y.2).
  - exact (element_map_eq f).
  - transitivity (fmap P f (fmap P g Z.2)).
    + apply func_proper. exact (element_map_eq g).
    + exact (symmetry (fmap_comp (IsFct := isFct P) f g Z.2)).
Qed.

(** The category retains actual elements, rather than maps from a unit set. *)

(** 此范畴直接保留元素，不把它们替换为从单位广集出发的映射。 *)

Program Definition ElementsCat
  : Cat
  := MakeCat (PshElement P)
    {|CatHomSet X Y := MakeSetC (ElementMap P X Y)
        {|set_equiv := ElementMapEq
        ; set_equivalence := ElementMapEq_Equivalence
        |}
    ; cat_id := element_map_id
    ; cat_comp X Y Z := element_map_comp
    |}.
Next Obligation.
  intros g g' H f f' K. apply comp_proper; assumption.
Qed.
Next Obligation. apply comp_id_r. Qed.
Next Obligation. apply comp_id_l. Qed.
Next Obligation. apply comp_assoc. Qed.

(** Forget the element, retaining the base object and arrow. *)

(** 忘却元素，保留基底对象与箭头。 *)

Program Definition ElementsBaseF
  : Fct ElementsCat C
  := MakeFct
    {|fobj X := X.1
    ; fmap X Y := ElementMapToHom
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Designated element equality gives a vertical arrow over identity. *)

(** 指定元素相等给出恒等基底上的垂直箭头。 *)

Program Definition element_conv {Γ : C} {A B : P Γ} (e : A ≈S B)
  : ElementMap P (Γ; A) (Γ; B)
  := MakeElementMap id {|element_map_eq := _|}.
Next Obligation.
  transitivity B; [exact e |].
  exact (symmetry (fmap_id (IsFct := isFct P) B)).
Qed.

(** Restriction gives the canonical arrow over a supplied substitution. *)

(** 限制给出给定替换上的标准箭头。 *)

Program Definition element_lift {Γ Δ : C} (σ : Hom Δ Γ) (A : P Γ)
  : ElementMap P (Δ; fmap P σ A) (Γ; A)
  := MakeElementMap σ {|element_map_eq := reflexivity _|}.

(** ** Cartesian Element Maps

    Keep [P] fixed. Every element map is cartesian: its element witness
    determines the factor's witness, while the base factor determines its
    equality class. No element witness is discarded or compared natively. *)

(** ** 笛卡尔元素映射

    保持 [P] 固定。每条元素映射均为笛卡尔态射：其元素见证确定分解的见证，
    基底分解确定其相等类；不丢弃元素见证，也不比较它们的原生相等。 *)

(** The cartesian factor retains the prescribed base arrow transparently. *)

(** 笛卡尔分解透明地保留指定基底箭头。 *)

Program Definition element_factor {X Y Z : PshElement P}
    (f : ElementMap P X Y) (g : ElementMap P Z Y)
    (u : Hom Z.1 X.1)
    (H : f ∘ u ≈ g)
  : ElementMap P Z X
  := MakeElementMap u {|element_map_eq := _|}.
Next Obligation.
  transitivity (fmap P g Y.2).
  - exact (element_map_eq g).
  - transitivity (fmap P (f ∘ u) Y.2).
    + exact (fmap_proper (IsFct := isFct P) _ _ (symmetry H) Y.2).
    + transitivity (fmap P u (fmap P f Y.2)).
      * exact (fmap_comp (IsFct := isFct P) u f Y.2).
      * apply func_proper. symmetry. exact (element_map_eq f).
Qed.

(** Every element map is cartesian, using the supplied equality witness. *)

(** 每条元素映射均为笛卡尔态射，使用给定的相等见证。 *)

Definition element_map_cartesian {X Y : PshElement P}
    (f : ElementMap P X Y)
  : f ⦂ Cart(ElementsBaseF).
Proof.
  intros Z g u H. exists (element_factor f g u H).
  refine {|this := _; that := _|}.
  - split; [reflexivity | exact H].
  - intros h [Hb _]. exact Hb.
Defined.

(** Canonical restriction chooses cartesian lifts with reflexive base
    identification. The chosen structure must be enabled explicitly. *)

(** 标准限制选择基底识别为自反的笛卡尔提升；选定结构须显式启用。 *)

Program Definition ElementsBaseF_HasCartLift
  : HasCartLift ElementsBaseF
  :=
  {|CartLift Y Γ σ := (Γ; fmap P σ Y.2)
  ; cartesian_lift_base Y Γ σ := eq_refl
  ; cartesian_lift Y Γ σ := MakeElementMap σ {|element_map_eq := reflexivity _|}
  |}.
Next Obligation. symmetry. apply comp_id_r. Qed.
Next Obligation. apply element_map_cartesian. Defined.

(** A total-space functor and a cartesian-to-pullback natural projection
    suffice for comprehension; the element projection supplies its lifts. *)

(** 全空间函子及把笛卡尔箭头送到拉回的自然投影已足够提供理解结构；
    元素投影提供其选定提升。 *)

Definition ElementsComprehension {T : Fct (ElementsCat) C}
    (π : T ⇒ ElementsBaseF) (Hπ : is_comprehension π)
  : Comprehension ElementsBaseF
  :=
  {|comprehension_lifts := ElementsBaseF_HasCartLift
  ; Comprehension_hasDisplayProjection :=
    {|ExtF := T
    ; projectionN := π
    ; comprehension_universal := Hπ
    |}
  |}.

End Elements.
