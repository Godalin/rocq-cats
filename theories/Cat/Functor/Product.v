From Cats Require Export
  Cat.Functor.Core.
From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Induced
  Cat.Product.Transport.

(** * Pairing Functors and Pointwise Products

    Product-valued diagrams use the existing product category. Pointwise
    products then use the chosen product bifunctor in the target category;
    no new universal-property proof is needed. *)

(** * 函子配对与逐点积

    积值图式使用已有的乘积范畴；逐点积随后使用目标范畴的选定积双函子，
    无需另证泛性质。 *)

(** The first projection keeps the first object and arrow components. *)

(** 第一投影保留对象及箭头的第一分量。 *)

Program Definition π1F (C : Cat) (D : Cat)
  : Fct (C ×C D) C
  := MakeFct
    {|fobj := fst
    ; fmap X Y := fst
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros [f g] [h k] [H K]. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** The second projection keeps the second components. *)

(** 第二投影保留第二分量。 *)

Program Definition π2F (C : Cat) (D : Cat)
  : Fct (C ×C D) D
  := MakeFct
    {|fobj := snd
    ; fmap X Y := snd
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros [f g] [h k] [H K]. exact K. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Pair two diagrams with a common source, retaining both arrow maps. *)

(** 将同源图式配对，保留两个箭头映射。 *)

Program Definition PairF {J : Cat} {C : Cat} {D : Cat}
    (F : Fct J C) (G : Fct J D)
  : Fct J (C ×C D)
  := MakeFct
    {|fobj i := (F i, G i)
    ; fmap i j f := (fmap F f, fmap G f)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g H. split; apply fmap_proper; exact H.
Qed.
Next Obligation. split; apply fmap_id. Qed.
Next Obligation. split; apply fmap_comp. Qed.

(** ** Fixing the Second Product Coordinate

    For categories [A], [B], [C] and [K : Fct (A ×C B) C], fixing
    an object of [B] gives the existing restriction [AtRF K b] on [A].
    An arrow of [B] then gives a natural transformation between these
    restrictions. This uses product
    categories, without choosing products inside any of the three categories. *)

(** ** 固定积的第二坐标

    给定范畴 [A]、[B]、[C] 及 [K : Fct (A ×C B) C]，固定 [B] 的一个
    对象就得到已有的限制函子 [AtRF K b]；[B] 中的箭头随后给出这些限制之间
    的自然变换。
    此处使用积范畴，不在这三个范畴内选取积结构。 *)

Section ProductRestrictions.
Context {A B C : Cat} (K : Fct (A ×C B) C).

(** The second-coordinate arrow acts at every first-coordinate object. *)

(** 第二坐标的箭头在每个第一坐标对象处作用。 *)

Program Definition ProductAtN {b b' : B} (a : Hom b b')
  : AtRF K b ⇒ AtRF K b'
  := MakeNat
    {|nt x := fmap K (X := (x, b)) (Y := (x, b')) (id, a)|}
    {|nat_naturality := _|}.
Next Obligation.
  cbn. rewrite <- !fmap_comp. apply fmap_proper.
  split; carw.
Qed.

(** Equal parameter arrows induce pointwise equal transformations. *)

(** 相等的参数箭头诱导逐点相等的自然变换。 *)

Global Instance product_at_proper {b b' : B}
  : Proper (≈[b,b'] ==> NatEq) (@ProductAtN b b').
Proof.
  intros a a' H x. cbn. apply fmap_proper.
  split; [reflexivity | exact H].
Defined.

(** An identity parameter arrow gives the identity transformation. *)

(** 恒等参数箭头给出恒等自然变换。 *)

Lemma product_at_id (b : B)
  : ProductAtN id[b] ≈N IdN.
Proof.
  intros x. exact (fmap_id (IsFct := isFct K) (X := (x,b))).
Defined.

(** Composition in the parameter becomes vertical composition. *)

(** 参数中的复合变成自然变换的垂直复合。 *)

Lemma product_at_comp {b b' b'' : B}
    (a' : Hom b' b'') (a : Hom b b')
  : ProductAtN (a' ∘ a)
    ≈N (ProductAtN a' ∘Nv ProductAtN a).
Proof.
  intros x. cbn. rewrite <- fmap_comp.
  apply fmap_proper.
  split; cbn; carw; reflexivity.
Defined.

(** A product arrow first changes the parameter, then the first coordinate. *)

(** 积中的箭头可先改变参数，再改变第一坐标。 *)

Lemma product_at_map {x y : A} {b b' : B}
    (f : Hom x y) (a : Hom b b')
  : fmap K (X := (x, b)) (Y := (y, b')) (f, a)
    ≈ fmap (AtRF K b') f ∘ ProductAtN a x.
Proof.
  cbn. rewrite <- fmap_comp. apply fmap_proper.
  split; cbn; carw; reflexivity.
Defined.

End ProductRestrictions.

(** Changing the first coordinate gives the other parameter transformation.
    Reuse second-coordinate naturality through the explicit flipped diagram. *)

(** 改变第一坐标给出另一参数自然变换；通过显式翻转图式，复用第二坐标自然性。 *)

Program Definition ProductFirstAtN {A B C : Cat}
    (K : Fct (A ×C B) C) {a a' : A} (f : Hom a a')
  : AtLF K a ⇒ AtLF K a'
  := MakeNat
    {|nt b := fmap K (X := (a,b)) (Y := (a',b)) (f,id)|}
    {|nat_naturality := _|}.
Next Obligation.
  exact (nat_naturality
    (ProductAtN (K ∘F PairF (π2F B A) (π1F B A)) f) f0).
Qed.

(** Restrict a natural comparison to one parameter value. *)

(** 将自然比较限制在一个参数值。 *)

Program Definition ProductRestrictionN {A B C : Cat}
    {K L : Fct (A ×C B) C} (β : K ⇒ L) (b : B)
  : AtRF K b ⇒ AtRF L b
  := MakeNat {|nt x := β (x, b)|} {|nat_naturality := _|}.
Next Obligation.
  exact (nat_naturality β (X := (X, b)) (Y := (Y, b)) (f, id)).
Qed.

(** Restriction preserves the specified pointwise equality of comparisons. *)

(** 限制保持比较所指定的逐点相等。 *)

Global Instance product_restriction_proper {A B C : Cat}
    {K L : Fct (A ×C B) C} (b : B)
  : Proper (NatEq ==> NatEq)
    (λ β : K ⇒ L, ProductRestrictionN β b).
Proof. intros β γ H x. exact (H (x, b)). Defined.

(** A natural comparison of product functors intertwines their parameter
    transformations. All four sides have their original, possibly different
    object maps; the equation compares transformations with fixed endpoints. *)

(** 积函子之间的自然比较与其参数自然变换相容。四条边沿用原有且可能不同的
    对象映射；方程比较固定两端之间的自然变换。 *)

Lemma product_at_natural {A B C : Cat}
    {K L : Fct (A ×C B) C} (β : K ⇒ L)
    {b b' : B} (a : Hom b b')
  : (ProductRestrictionN β b' ∘Nv ProductAtN K a) ≈N
      (ProductAtN L a ∘Nv ProductRestrictionN β b).
Proof.
  intros x. exact (nat_naturality β (X := (x, b)) (Y := (x, b')) (id, a)).
Defined.

(** Repackage a product-labelled induced category as a product of induced
    categories. The object and arrow maps are identities; category law
    fields need not be natively equal. *)

(** 将带积标签的诱导范畴重新包装为诱导范畴的积。对象及箭头映射均为恒等，
    不要求范畴定律字段原生相等。 *)

Program Definition InducedProductF
    {C : Cat} {D : Cat} (X : Type) (Y : Type)
    (j : X → C) (k : Y → D)
  : Fct (InducedCat (C := C ×C D) (X * Y)
        (λ xy, (j (fst xy), k (snd xy))))
      (InducedCat X j ×C InducedCat Y k)
  := MakeFct
    {|fobj xy := xy
    ; fmap x y f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

(** The reverse repackaging retains the same computational data. *)

(** 反向重新包装保留相同的计算数据。 *)

Program Definition InducedProductInvF
    {C : Cat} {D : Cat} (X : Type) (Y : Type)
    (j : X → C) (k : Y → D)
  : Fct (InducedCat X j ×C InducedCat Y k)
      (InducedCat (C := C ×C D) (X * Y)
        (λ xy, (j (fst xy), k (snd xy))))
  := MakeFct
    {|fobj xy := xy
    ; fmap x y f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

(** Pointwise products reuse the chosen product bifunctor of the target. *)

(** 逐点积复用目标范畴的选定积双函子。 *)

Definition PointwiseProductF {J : Cat} {C : Cat}
    `{HP : !HasProduct C} (F G : Fct J C)
  : Fct J C
  := ProductF ∘F PairF F G.

(** Component maps induce a map of pointwise products. *)

(** 分量映射诱导逐点积之间的映射。 *)

Program Definition PointwiseProductN {J : Cat} {C : Cat}
    `{HP : !HasProduct C} {F F' G G' : Fct J C}
    (α : F ⇒ F') (β : G ⇒ G')
  : PointwiseProductF F G ⇒ PointwiseProductF F' G'
  := MakeNat {|nt i := α i × β i|} {|nat_naturality := _|}.
Next Obligation.
  change ((α Y × β Y) ∘ (fmap F f × fmap G f)
    ≈ (fmap F' f × fmap G' f) ∘ (α X × β X)).
  rewrite <- !cross_comp,
    (nat_naturality α f), (nat_naturality β f). reflexivity.
Qed.

(** ** Natural Comparisons of Product-Valued Functors

    Projection comparisons determine a comparison into a product category.
    Retain each supplied component and inverse without identifying objects
    or functor records by native equality. *)

(** ** 积值函子的自然比较

    投影上的比较决定到乘积范畴的比较。保留给定分量及逆，
    不以原生相等识别对象或函子记录。 *)

(** Pair the two prescribed natural-isomorphism components. *)

(** 配对两份指定自然同构的分量。 *)

Program Definition ProdNatIso {J C D : Cat}
    {H K : Fct J (C ×C D)}
    (α : (π1F C D ∘F H) ≅N (π1F C D ∘F K))
    (β : (π2F C D ∘F H) ≅N (π2F C D ∘F K))
  : H ≅N K
  := (MakeNat {|nt X := (α.1 X, β.1 X)|} {|nat_naturality := _|};
      λ X, (((α.2 X).1, (β.2 X).1); _)).
Next Obligation.
  split; [exact (nat_naturality α.1 f) | exact (nat_naturality β.1 f)].
Qed.
Next Obligation.
  split; split;
    [exact (fst (α.2 _).2) | exact (fst (β.2 _).2) |
      exact (snd (α.2 _).2) | exact (snd (β.2 _).2)].
Qed.

(** The first projection of a paired functor recovers its first factor. *)

(** 配对函子的第一投影恢复其第一因子。 *)

Program Definition FstPairIso {J C D : Cat}
    (F : Fct J C) (G : Fct J D)
  : (π1F C D ∘F PairF F G) ≅N F
  := (MakeNat {|nt X := id|} {|nat_naturality := _|}; _).
Next Obligation. cbn. carw. Qed.
Next Obligation.
  intro X. exists id.
  split; apply comp_id_l.
Defined.

(** The second projection recovers the second factor. *)

(** 第二投影恢复第二因子。 *)

Program Definition SndPairIso {J C D : Cat}
    (F : Fct J C) (G : Fct J D)
  : (π2F C D ∘F PairF F G) ≅N G
  := (MakeNat {|nt X := id|} {|nat_naturality := _|}; _).
Next Obligation. cbn. carw. Qed.
Next Obligation.
  intro X. exists id.
  split; apply comp_id_l.
Defined.

(** * Comparisons from Binary-Product Preservation

    Preservation is supplied as a family of candidate universal properties.
    No terminal object or terminal preservation is needed. The comparison
    maps use the original transparent product mediators. *)

(** * 从二元积保持性得到比较

    保持性以一族候选泛性质给出，不需要终对象或终对象保持性。比较映射使用
    原有的透明积中介。 *)

Local Open Scope ob_scope.

(** ** Comparing Chosen Products

    Fix chosen binary products in both categories and a functor preserving
    the source cones. Construct their canonical comparison and derive its
    pairing and naturality equations using only these cones. *)

(** ** 比较选定积

    固定两侧的选定二元积和保持来源锥的函子。仅用这些锥构造规范比较，并
    导出配对和自然性方程。 *)

Section ProductPreservation.
Context {C D : Cat} (F : Fct C D).
Context `{PC : !HasProduct C} `{PD : !HasProduct D}.
Context
  (preserves : ∀ X Y : C,
    is_product (F X) (F Y) (F (X × Y)) (fmap F π1) (fmap F π2)).

(** Preservation of the chosen cones extends to any candidate product.
    Transport through its canonical apex isomorphism; no target product
    choice, terminal structure or equality of witnesses is needed. *)

(** 选定锥的保持性推广到任意候选积。沿规范顶点同构运输，不需要目标积
    选择、终对象结构或见证相等。 *)

Definition preserved_product_cone {X Y P : C}
    {p : Hom P X} {q : Hom P Y} (HP : is_product X Y P p q)
  : is_product (F X) (F Y) (F P) (fmap F p) (fmap F q).
Proof.
  pose (i := product_unique (@product_universal C PC X Y) HP).
  refine (product_apex_iso (preserves X Y)
    (fmap F i.1; fct_is_iso F i.1 i.2) (fmap F p) (fmap F q) _ _).
  - change (fmap F p ∘ fmap F i.1 ≈ fmap F π1).
    rewrite <- fmap_comp. apply fmap_proper.
    exact (fst (this (HP _ π1 π2).2)).
  - change (fmap F q ∘ fmap F i.1 ≈ fmap F π2).
    rewrite <- fmap_comp. apply fmap_proper.
    exact (snd (this (HP _ π1 π2).2)).
Defined.

(** The two product universal properties determine the canonical isomorphism. *)

(** 两个积泛性质确定规范同构。 *)

Definition preserved_product_iso (X Y : C)
  : F (X × Y) ≅ (F X × F Y)
  := product_unique (preserves X Y) product_universal.

(** The inverse comparison is the mediator into the image product cone. *)

(** 逆比较是指向像积锥的中介。 *)

Definition preserved_product_inv (X Y : C)
  : Hom (F X × F Y) (F (X × Y))
  := (preserves X Y _ π1 π2).1.

(** Its projections are the chosen target projections in specified equality. *)

(** 按指定相等，其两个投影就是选定的目标投影。 *)

Lemma preserved_product_inv_β (X Y : C)
  : (fmap F π1 ∘ preserved_product_inv X Y ≈ π1) ∧
    (fmap F π2 ∘ preserved_product_inv X Y ≈ π2).
Proof. exact (this (preserves X Y _ π1 π2).2). Qed.

(** The image pairing factors through the inverse comparison. *)

(** 配对的像通过逆比较分解。 *)

Lemma preserved_pair {X Y Z : C} (f : Hom Z X) (g : Hom Z Y)
  : fmap F ⟨f, g⟩ ≈ preserved_product_inv X Y ∘ ⟨fmap F f, fmap F g⟩.
Proof.
  apply (product_cone_ext (preserves X Y)).
  - rewrite <- !comp_assoc, <- fmap_comp, product_β1,
      (fst (preserved_product_inv_β X Y)), product_β1. reflexivity.
  - rewrite <- !comp_assoc, <- fmap_comp, product_β2,
      (snd (preserved_product_inv_β X Y)), product_β2. reflexivity.
Qed.

(** The inverse comparison is natural in both factors. *)

(** 逆比较在两个因子上自然。 *)

Lemma preserved_product_inv_natural {X Y X' Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : fmap F (f × g) ∘ preserved_product_inv X Y
    ≈ preserved_product_inv X' Y' ∘ (fmap F f × fmap F g).
Proof.
  apply (product_cone_ext (preserves X' Y')).
  - rewrite <- !comp_assoc, <- fmap_comp, cross_η, product_β1,
      fmap_comp, (comp_assoc (fmap F f)), (fst (preserved_product_inv_β X Y)),
      (fst (preserved_product_inv_β X' Y')), cross_η, product_β1.
    reflexivity.
  - rewrite <- !comp_assoc, <- fmap_comp, cross_η, product_β2,
      fmap_comp, (comp_assoc (fmap F g)), (snd (preserved_product_inv_β X Y)),
      (snd (preserved_product_inv_β X' Y')), cross_η, product_β2.
    reflexivity.
Qed.

End ProductPreservation.

(** ** Product Comparisons along a Natural Transformation

    Fix two functors with the same source and target, named product
    choices and preservation witnesses. Naturality at both projections
    identifies their inverse comparisons by image-product uniqueness. *)

(** ** 沿自然变换的积比较

    固定同源同目标的两个函子、具名积选择及保持见证。两个投影处的自然性
    通过像积唯一性确定逆比较的相容性。 *)

Section ProductBoundary.
Context {C D : Cat} (F G : Fct C D).
Context `{PC : !HasProduct C} `{PD : !HasProduct D}.
Context
  (preservesF : ∀ X Y : C,
    is_product (F X) (F Y) (F (X × Y)) (fmap F π1) (fmap F π2)).
Context
  (preservesG : ∀ X Y : C,
    is_product (G X) (G Y) (G (X × Y)) (fmap G π1) (fmap G π2)).
Context (α : F ⇒ G).

(** The comparison square commutes for every natural transformation,
    including those with noninvertible components. *)

(** 对任意自然变换，比较方块都交换，分量无需可逆。 *)

Lemma preserved_product_inv_boundary (X Y : C)
  : α (X × Y) ∘ preserved_product_inv F preservesF X Y
    ≈ preserved_product_inv G preservesG X Y ∘ (α X × α Y).
Proof.
  apply (product_cone_ext (preservesG X Y)).
  - rewrite <- !comp_assoc, <- (nat_naturality α π1), comp_assoc,
      (fst (preserved_product_inv_β F preservesF X Y)),
      (fst (preserved_product_inv_β G preservesG X Y)), cross_η, product_β1.
    reflexivity.
  - rewrite <- !comp_assoc, <- (nat_naturality α π2), comp_assoc,
      (snd (preserved_product_inv_β F preservesF X Y)),
      (snd (preserved_product_inv_β G preservesG X Y)), cross_η, product_β2.
    reflexivity.
Qed.

End ProductBoundary.

(** ** Composition with Binary Products Only

    Fix three categories with independently chosen products and two
    functors preserving their source cones. Candidate preservation gives
    the composite cones. Its inverse comparison is independent, up to
    specified equality, of the supplied composite preservation witness. *)

(** ** 只依赖二元积的复合

    固定三个具有独立积选择的范畴及两个保持来源锥的函子。候选保持性给出
    复合锥。按指定相等，复合的逆比较不依赖另给的复合保持见证。 *)

Section ProductComposition.
Context {C D E : Cat} (F : Fct C D) (G : Fct D E).
Context `{PC : !HasProduct C} `{PD : !HasProduct D}.
Context
  (preservesF : ∀ X Y : C,
    is_product (F X) (F Y) (F (X × Y)) (fmap F π1) (fmap F π2)).
Context
  (preservesG : ∀ X Y : D,
    is_product (G X) (G Y) (G (X × Y)) (fmap G π1) (fmap G π2)).

(** Choose the composite candidate by the existing apex transport. There
    is no new choice of products or implicit preservation instance. *)

(** 通过既有顶点运输给出复合候选，不另选积，也不隐式注册保持实例。 *)

Definition preserved_product_comp (X Y : C)
  : is_product ((G ∘F F) X) ((G ∘F F) Y)
      ((G ∘F F) (X × Y))
      (fmap (G ∘F F) π1) (fmap (G ∘F F) π2)
  := preserved_product_cone G preservesG (preservesF X Y).

Context `{PE : !HasProduct E}.
Context
  (preservesGF : ∀ X Y : C,
    is_product ((G ∘F F) X) ((G ∘F F) Y)
      ((G ∘F F) (X × Y))
      (fmap (G ∘F F) π1) (fmap (G ∘F F) π2)).

(** Any supplied composite witness has the same inverse comparison as
    the two consecutive comparisons. The witnesses need not be equal. *)

(** 任意指定复合见证的逆比较均与连续两次比较相等，无需见证本身相等。 *)

Lemma preserved_product_inv_comp (X Y : C)
  : preserved_product_inv (G ∘F F) preservesGF X Y
    ≈ fmap G (preserved_product_inv F preservesF X Y)
      ∘ preserved_product_inv G preservesG (F X) (F Y).
Proof.
  symmetry. apply (preservesGF X Y _ π1 π2).2. split.
  - change (fmap G (fmap F π1) ∘
      (fmap G (preserved_product_inv F preservesF X Y) ∘
        preserved_product_inv G preservesG (F X) (F Y)) ≈ π1).
    rewrite <- comp_assoc, <- fmap_comp,
      (fst (preserved_product_inv_β F preservesF X Y)).
    exact (fst (preserved_product_inv_β G preservesG (F X) (F Y))).
  - change (fmap G (fmap F π2) ∘
      (fmap G (preserved_product_inv F preservesF X Y) ∘
        preserved_product_inv G preservesG (F X) (F Y)) ≈ π2).
    rewrite <- comp_assoc, <- fmap_comp,
      (snd (preserved_product_inv_β F preservesF X Y)).
    exact (snd (preserved_product_inv_β G preservesG (F X) (F Y))).
Defined.

End ProductComposition.
