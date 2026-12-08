From Cats Require Export
  Cat.Cartesian.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Monoidal.Monoid
  Cat.Monoidal.Lifting
  Cat.Monoidal.Strength
  Cat.Monoidal.Symmetric.
From Cats Require Import
  Cat.Monoidal.Bifct
  Cat.Product.Transport.

Local Open Scope monoidal_scope.

(** * Cartesian Monoidal Structure

    Chosen binary products and a terminal object supply the tensor and
    unit. All comparisons are built from their universal properties;
    pentagon and triangle follow by comparing projections. *)

(** * 笛卡尔幺半结构

    选定二元积及终对象提供张量和单位。全部比较由其泛性质构造，五边形与三角形
    通过比较投影证明。 *)

(** ** Product tensor and associativity

    Binary products supply both tensor actions and the associator satisfying
    the pentagon. No terminal object is needed. *)

(** ** 积张量与结合性

    二元积给出两侧张量作用及满足五边形律的结合子，不需要终对象。 *)

Section ProductTensor.
Context {C : Cat} `{HP : !HasProduct C}.

(** The chosen product bifunctor supplies both tensor actions. *)

(** 选定的积双函子提供两侧张量作用。 *)

Global Instance HasProduct_HasBinoidal
  : HasBinoidal C
  := BifctHasBinoidal ProductF.

(** Product reassociation is natural in the three factors. *)

(** 积的括号重排在三个因子上自然。 *)

Program Definition CartAssociatorN
  : Tensor3LF ProductF ⇒ Tensor3RF ProductF
  :=
  {|nt '((X, Y), Z)
    := product_assoc.1
  |}.
Next Obligation.
  destruct X as [[A B] D], Y as [[A' B'] D'],
    f as [[a b] d]. cbn.
  rewrite !cross_η.
  repeat (apply (snd (product_eq_iff _ _)); split).
  all: repeat (progress (rewrite
    ?comp_assoc, ?product_comp_β1, ?product_comp_β2,
    ?product_β1, ?product_β2)); reflexivity.
Qed.

(** The product associator retains its chosen inverse. *)

(** 积的结合子保留选定的逆。 *)

Local Program Definition CartAssocIsoN
  : Tensor3LF ProductF ≅N Tensor3RF ProductF
  := (CartAssociatorN;
      λ '((X, Y), Z), product_assoc.2).

(** The product pentagon follows by comparing the four projection paths. *)

(** 积的五边形由比较四条投影路径得到。 *)

Local Lemma cart_tensor_pentagon
  : is_tensor_pentagon ProductF CartAssocIsoN.
Proof.
  intros W X Y Z. cbn.
  rewrite !cross_η.
  repeat (apply (snd (product_eq_iff _ _)); split).
  all: repeat (progress (rewrite
    ?comp_assoc, ?product_comp_β1, ?product_comp_β2,
    ?product_β1, ?product_β2, ?comp_id_l, ?comp_id_r));
    reflexivity.
Qed.

(** Equip the product tensor with its coherent associator. *)

(** 为积张量装配满足相干律的结合子。 *)

Global Instance HasProduct_HasTensorAssoc
  : HasTensorAssoc C
  := BifctHasAssoc ProductF CartAssocIsoN
      cart_tensor_pentagon.

End ProductTensor.

(** ** Cartesian unitors

    Use the terminal object and the products selected by one cartesian interface. *)

(** ** 笛卡尔单位子

    使用同一份笛卡尔接口选定的终对象和积。 *)

Section CartUnitors.
Context {C : Cat} `{HC : !HasCart C}.

(** Projection from a product with the terminal object on the left. *)

(** 从左侧带终对象的积取投影。 *)

Program Definition CartUnitorLN
  : (1 ×-) ⇒ IdF
  :=
  {|nt X := π2
  |}.
Next Obligation.
  rewrite cross_η, product_β2. reflexivity.
Qed.

(** Projection from a product with the terminal object on the right. *)

(** 从右侧带终对象的积取投影。 *)

Program Definition CartUnitorRN
  : (-× 1) ⇒ IdF
  :=
  {|nt X := π1
  |}.
Next Obligation.
  rewrite cross_η, product_β1. reflexivity.
Qed.

(** The inverse left unitor pairs the terminal arrow and identity.
    This witness remains transparent, including in concrete models. *)

(** 左单位子的逆将终箭头与恒等配对；这个见证保持透明，也适用于具体模型计算。 *)

Definition CartUnitorLIso
  : (1 ×-) ≅N IdF.
Proof.
  exists CartUnitorLN. intros X.
  exists ⟨!, id⟩. split.
  - change ((⟨!, id⟩ : Hom X (1 × X)) ∘ π2 ≈ id).
    rewrite product_comp_r, comp_id_l. symmetry.
    apply product_pair_unique. split.
    + transitivity (! : Hom (1 × X) 1);
        [apply term_η | symmetry; apply term_η].
    + apply comp_id_r.
  - apply product_β2.
Defined.

(** The inverse right unitor pairs identity and the terminal arrow. *)

(** 右单位子的逆将恒等与终箭头配对。 *)

Definition CartUnitorRIso
  : (-× 1) ≅N IdF.
Proof.
  exists CartUnitorRN. intros X.
  exists ⟨id, !⟩. split.
  - change ((⟨id, !⟩ : Hom X (X × 1)) ∘ π1 ≈ id).
    rewrite product_comp_r, comp_id_l. symmetry.
    apply product_pair_unique. split.
    + apply comp_id_r.
    + transitivity (! : Hom (X × 1) 1);
        [apply term_η | symmetry; apply term_η].
  - apply product_β1.
Defined.

Global Instance HasCart_HasTensorUnitors
  : HasTensorUnitors C
  := BifctHasUnitors ProductF 1 CartUnitorLIso CartUnitorRIso.

(** The triangle relates precisely these product comparisons. *)

(** 三角形连接这些选定的积比较。 *)

Global Program Instance HasCart_IsPremonoidal
  : IsPremonoidal C
  := {|tensor_triangle := _|}.
Next Obligation.
  cbn. repeat first [rewrite cross_η
    | rewrite product_comp_r | rewrite comp_assoc
    | rewrite product_β1 | rewrite product_β2
    | rewrite comp_id_l | rewrite comp_id_r].
  reflexivity.
Qed.

End CartUnitors.

(** ** Cartesian monoidal views

    Assemble the structure from the selected terminal object and products. *)

(** ** 笛卡尔幺半视图

    从选定的终对象和积装配结构。 *)

Section ProductViews.
Context {C : Cat} `{HC : !HasCart C}.

(** Name the monoidal interface inferred from the cartesian components. *)

(** 为从笛卡尔组件推断出的幺半接口命名。 *)

Definition CartCat_HasMonoidal
  : HasMonoidal C
  := _.

(** Pack the category with the same cartesian components. *)

(** 用同一组笛卡尔组件打包范畴。 *)

Definition CartMonoidalCat
  : MonoidalCat
  := MakeMonoidalCat C _ _ _ _ _.

(** The derived tensor action agrees with the selected product bimap. *)

(** 导出的张量作用与选定积的二元映射相等。 *)

Lemma cartesian_tensor_map {X X' Y Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : tensor_map f g
    ≈ f × g.
Proof. apply bifct_sequence. Qed.

(** Internal monoids for finite products are a specialization of the same
    monoid-object definition. Their multiplication has type [M × M → M]
    and their unit has type [1 → M]. *)

(** 有限积中的内部幺半群是同一个幺半群对象定义的特化，乘法类型为 [M × M → M]，
    单位类型为 [1 → M]。 *)

Definition CartMonoid
  : Type
  := MonoidObj C.

(** In the familiar internal-monoid form, pairing with the unit on the
    left followed by multiplication is the identity. *)

(** 在通常的内部幺半群形式下，先在左侧与单位配对，再乘法，得到恒等。 *)

Lemma cartesian_monoid_unit_l (A : CartMonoid)
  : m[A] ∘ ⟨e[A] ∘ !, id⟩ ≈ id.
Proof.
  pose proof (monoid_obj_unit_l (isMonoidObj A)) as H.
  rewrite cartesian_tensor_map in H.
  change (m[A] ∘ (e[A] × id) ≈ π2) in H.
  transitivity ((m[A] ∘ (e[A] × id)) ∘
    (⟨!, id⟩ : Hom A (1 × A))).
  - symmetry. rewrite comp_assoc.
    apply comp_proper; [reflexivity |].
    etransitivity.
    + exact (product_comp_l (! : Hom A 1) id[A] e[A] id[A]).
    + rewrite comp_id_l. reflexivity.
  - rewrite H. apply product_β2.
Qed.

(** The corresponding right unit equation uses the same chosen structure. *)

(** 右单位方程使用同一个选定结构。 *)

Lemma cartesian_monoid_unit_r (A : CartMonoid)
  : m[A] ∘ ⟨id, e[A] ∘ !⟩ ≈ id.
Proof.
  pose proof (monoid_obj_unit_r (isMonoidObj A)) as H.
  rewrite cartesian_tensor_map in H.
  change (m[A] ∘ (id × e[A]) ≈ π1) in H.
  transitivity ((m[A] ∘ (id × e[A])) ∘
    (⟨id, !⟩ : Hom A (A × 1))).
  - symmetry. rewrite comp_assoc.
    apply comp_proper; [reflexivity |].
    etransitivity.
    + exact (product_comp_l id[A] (! : Hom A 1) id[A] e[A]).
    + rewrite comp_id_l. reflexivity.
  - rewrite H. apply product_β1.
Qed.

(** Associativity uses the canonical reassociation of chosen products. *)

(** 结合律使用选定积的规范括号重排。 *)

Lemma cartesian_monoid_assoc (A : CartMonoid)
  : m[A] ∘ (m[A] × id)
    ≈ m[A] ∘ (id × m[A]) ∘ product_assoc.1.
Proof.
  pose proof (monoid_obj_assoc (isMonoidObj A)) as H.
  rewrite !cartesian_tensor_map in H. exact H.
Qed.

End ProductViews.

(** ** Cartesian Exchange

    Finite products extend their existing monoidal structure by canonical
    exchange. Only the new symmetry laws are proved here; all premonoidal
    data and coherence are inherited from the same cartesian parent. *)

(** ** 笛卡尔交换

    有限积通过规范交换扩展其已有幺半结构。此处仅证明新增对称定律，全部
    预幺半数据与相干性都继承自同一笛卡尔父结构。 *)

Section ProductExchange.
Context {C : Cat} `{HP : !HasProduct C}.

(** Swapping the two projections gives the symmetry of the selected product tensor. *)

(** 交换两个投影给出所选积张量的对称子。 *)

Global Program Instance HasProduct_HasTensorSym
  : HasTensorSym C
  :=
  {|tensor_sym X Y := ⟨π2, π1⟩
  ; tensor_sym_central X Y := tensor_arrow_central _
  |}.
Next Obligation.
  rewrite product_comp_r, product_β1, product_β2.
  apply product_pair_η.
Qed.
Next Obligation.
  change (⟨π2, π1⟩ ∘ (f × id[Y])
    ≈ (id[Y] × f) ∘ ⟨π2, π1⟩).
  rewrite !cross_η.
  repeat (apply (snd (product_eq_iff _ _)); split).
  all: repeat (progress (rewrite
    ?comp_assoc, ?product_comp_β1, ?product_comp_β2,
    ?product_β1, ?product_β2, ?comp_id_l, ?comp_id_r));
    reflexivity.
Qed.

(** The cartesian exchange and product associator satisfy the hexagon. *)

(** 笛卡尔交换与积结合子满足六边形。 *)

Global Program Instance HasProduct_IsSymHexagon
  : IsSymHexagon C
  :=
  {|tensor_sym_hexagon := _|}.
Next Obligation.
  unfold product_assoc. cbn.
  rewrite !cross_η.
  repeat (apply (snd (product_eq_iff _ _)); split).
  all: repeat (progress (rewrite
    ?comp_assoc, ?product_comp_β1, ?product_comp_β2,
    ?product_β1, ?product_β2, ?comp_id_l, ?comp_id_r));
    reflexivity.
Qed.

End ProductExchange.

(** Complete symmetric assembly with the chosen unit. *)

(** 用选定的单位对象完成对称结构的装配。 *)

Section Exchange.
Context {C : Cat} `{HC : !HasCart C}.

(** The cartesian exchange interchanges the two unitors. *)

(** 笛卡尔交换互换两个单位子。 *)

Global Program Instance HasCart_IsSymUnit
  : IsSymUnit C
  :=
  {|tensor_sym_unit := _|}.
Next Obligation. apply product_β2. Qed.

(** Pack the product swap and its coherence with the associator and unitors. *)

(** 将积的对称子及其与结合子、单位子的相干律打包为对称预幺半范畴。 *)

Definition CartSymPremonoidalCat
  : SymPremonoidalCat
  := MakeSymPremonoidalCat C _ _ _ _ _ _ _.

(** Product interchange upgrades the same symmetric premonoidal category. *)

(** 积张量的交换律将同一对称预幺半范畴提升为对称幺半范畴。 *)

Definition CartSymMonoidalCat
  : SymMonoidalCat
  := MakeSymMonoidalCat C _ _ _ _ _ _ _ _.

End Exchange.

(** ** Cartesian Strength and Context Projection *)

(** ** 笛卡尔强度与上下文投影 *)

(** Discarding the ordinary context after strength preserves the effectful
    input. This follows from naturality into the terminal context and the
    strength unit law, without assuming the functor preserves products. *)

(** 强度之后丢弃通常上下文，保留带效应输入。这来自到终上下文的自然性及强度
    单位律，不假定函子保持积。 *)

Lemma cartesian_strength_projection {C : Cat}
    `{HC : !HasCart C} {F : Fct C C}
    `{S : !HasStrength F} (X Y : C)
  : fmap F (π2 : Hom (X × Y) Y) ∘ st[X; Y] ≈ π2.
Proof.
  pose proof (strength_natural (! : Hom X 1) (id[Y])) as H.
  rewrite !(cartesian_tensor_map (HC := HC)) in H.
  change (st[1; Y] ∘ (! × fmap F (id[Y]))
    ≈ fmap F (! × id[Y]) ∘ st[X; Y]) in H.
  rewrite fmap_id in H.
  transitivity ((fmap F (π2 : Hom (1 × Y) Y) ∘ st[1; Y]) ∘
    ((! : Hom X 1) × id[F Y])).
  - rewrite comp_assoc, H, <- comp_assoc, <- fmap_comp,
      cross_η, product_β2, comp_id_l. reflexivity.
  - rewrite (strength_unit S Y). cbn.
    rewrite cross_η, product_β2, comp_id_l.
    reflexivity.
Qed.

(** ** Cartesian Binary Lifting

    Transport generic lax lifting laws along the comparison between the
    derived tensor action and the selected product map. No pure map,
    exponentials or strength are needed. *)

(** ** 笛卡尔二元提升

    沿导出张量作用与选定积映射的比较运输一般 lax 提升定律。不要求纯值映射、
    指数或强度。 *)

Section Lifting.
Context {C D : Cat}
  `{HC : !HasCart C} `{HD : !HasCart D}
  (L : LaxMonoidalFct C D).

(** Naturality at the ordinary product maps of both categories. *)

(** 关于两个范畴中通常积映射的自然性。 *)

Lemma cartesian_lift2_pre {X Y X' Y' Z : C}
    (f : Hom (X' × Y') Z)
    (g : Hom X X') (h : Hom Y Y')
  : lift₂[L; f] ∘ (fmap L g × fmap L h)
    ≈ lift₂[L; f ∘ (g × h)].
Proof.
  pose proof (lax_lift2_pre L f g h) as H.
  rewrite !(cartesian_tensor_map (HC := HD)), !(cartesian_tensor_map (HC := HC)) in H. exact H.
Qed.

(** A product associativity diagram lifts through the same lax structure. *)

(** 积的结合图通过同一个 lax 结构提升。 *)

Lemma cartesian_lift2_assoc {X Y Z U V T : C}
    (f : Hom (X × Y) U) (g : Hom (U × Z) T)
    (h : Hom (Y × Z) V) (k : Hom (X × V) T)
    (H : g ∘ (f × id) ≈ k ∘ (id × h) ∘ product_assoc.1)
  : lift₂[L; g] ∘ (lift₂[L; f] × id)
    ≈ lift₂[L; k] ∘ (id × lift₂[L; h]) ∘ product_assoc.1.
Proof.
  rewrite <- !(cartesian_tensor_map (HC := HC)) in H.
  pose proof (lax_lift2_assoc L f g h k H) as E.
  rewrite ?(cartesian_tensor_map (HC := HD)), ?(cartesian_tensor_map (HC := HC)) in E. exact E.
Qed.

End Lifting.
