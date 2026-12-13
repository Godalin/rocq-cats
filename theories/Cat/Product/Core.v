From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal.

(** * Product Objects *)

(** * 积对象 *)

(** Every cone over the pair has a unique mediator to the candidate product. *)

(** 对象对上的每个锥到候选积都有唯一中介。 *)

Definition is_product {C : Cat} (X Y P : C)
    (p : Hom P X) (q : Hom P Y)
  := ∀ Z (f : Hom Z X) (g : Hom Z Y),
    ∃ h : Hom Z P, is_unique (λ h, p ∘ h ≈ f ∧ q ∘ h ≈ g) h.

(** Chosen binary products, their projections and universal properties. *)

(** 选定二元积、投影及其泛性质。 *)

Minks.Mixin HasProduct (C : Cat)
  :=
  { Prod : C → C → C
  ; π1 {X Y : C} : Hom (Prod X Y) X
  ; π2 {X Y : C} : Hom (Prod X Y) Y

  ; product_universal {X Y : C} : is_product X Y (Prod X Y) π1 π2
  }.

Arguments Prod {_ _} _%_ob _%_ob.
Arguments π1 {_ _ _ _}.
Arguments π2 {_ _ _ _}.
Arguments product_universal {_ _ _ _} _ _ _.

Notation "X '×' Y" := (Prod X Y)
  (at level 41, right associativity)
  : ob_scope.

(** Fix chosen binary products in [C]. Pair arrows from [Z] into [X] and [Y]
    using their universal property. *)

(** 固定 [C] 中的选定二元积，利用泛性质配对从 [Z] 到 [X] 和 [Y] 的两条态射。 *)

Section ChosenProduct.
Context {C : Cat} `{HP : !HasProduct C} {X Y Z : C}.

(** The Type-valued universal property supplies the chosen mediator. *)

(** Type 值泛性质给出选定中介。 *)

Definition pair (f : Hom Z X) (g : Hom Z Y)
  : Hom Z (X × Y)
  := (product_universal Z f g).1.

(** Pairing is the unique arrow with the given two projections. *)

(** 配对是具有给定两个投影的唯一箭头。 *)

Theorem product_pair_unique (f : Hom Z X) (g : Hom Z Y)
  : is_unique (λ h, π1 ∘ h ≈ f ∧ π2 ∘ h ≈ g) (pair f g).
Proof. exact (product_universal Z f g).2. Qed.

End ChosenProduct.

Arguments pair {_ _ _ _ _} _ _.
Arguments product_pair_unique {_ _ _ _} _ _ _.

Notation "'⟨' f ',' g '⟩'" := (pair f g)
  (at level 0, format "⟨ f , g ⟩")
  : hom_scope.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance product_pair_proper {C : Cat}
    `{HP : !HasProduct C} {X Y Z : C}
  : Proper (≈[Z,X] ==> ≈[Z,Y] ==> ≈[Z,X × Y]) pair.
Proof.
  intros f f' Hf g g' Hg.
  destruct (product_pair_unique Z f g) as [[H1 H2] _].
  apply (product_pair_unique Z f' g'). split.
  - transitivity f; assumption.
  - transitivity g; assumption.
Qed.

Notation "'π1[' X ',' Y ']'" := (@π1 _ _ X Y)
  (at level 0, format "π1[ X , Y ]")
  : hom_scope.

Notation "'π2[' X ',' Y ']'" := (@π2 _ _ X Y)
  (at level 0, format "π2[ X , Y ]")
  : hom_scope.



(** ** Uniqueness of Product Objects

    Fix a category [C] and two candidate product cones over the same objects.
    Their universal properties give an isomorphism of vertices, without
    assuming chosen products. *)

(** ** 积对象的唯一性

    固定范畴 [C] 及相同对象上的两个候选积锥，由各自的泛性质得到顶点同构，不要求选定积结构。 *)

Section Product.
Context {C : Cat}.

Tactic Notation "elim_product" constr(H) "as" ident(h) :=
  let Hh1 := fresh "H" h "1" in
  let Hh2 := fresh "H" h "2" in
  let Hh_unique := fresh "H" h "_unique" in
  destruct H as (h & (Hh1 & Hh2) & Hh_unique).

Context {X Y P Q : C}.
Context {p1 : Hom P X} {p2 : Hom P Y}.
Context {q1 : Hom Q X} {q2 : Hom Q Y}.

(** Candidate binary products are isomorphic by their universal properties. *)

(** 候选二元积由泛性质彼此同构。 *)

Theorem product_unique
  : is_product X Y P p1 p2
  → is_product X Y Q q1 q2
  → P ≅ Q.
Proof.
  intros HP HQ.
  exists (HQ P p1 p2).1, (HP Q q1 q2).1.
  destruct (HP Q q1 q2) as [f [[Hf1 Hf2] Hf_unique]].
  destruct (HQ P p1 p2) as [g [[Hg1 Hg2] Hg_unique]].
  split; simpl.
  - destruct (HP P p1 p2) as [h [_ Hh_unique]].
    assert (Hid : id ≈ h).
    { apply Hh_unique; split; rewrite comp_id_r; reflexivity. }
    rewrite Hid. apply Hh_unique; split; rewrite <- comp_assoc.
    + rewrite Hf1, Hg1. reflexivity.
    + rewrite Hf2, Hg2. reflexivity.
  - destruct (HQ Q q1 q2) as [h [_ Hh_unique]].
    assert (Hid : id ≈ h).
    { apply Hh_unique; split; rewrite comp_id_r; reflexivity. }
    rewrite Hid. apply Hh_unique; split; rewrite <- comp_assoc.
    + rewrite Hg1, Hf1. reflexivity.
    + rewrite Hg2, Hf2. reflexivity.
Defined.

End Product.

Notation "P '⦂' '≅' X '×' Y 'with' p1 ',' p2"
  := (is_product X Y P p1 p2)
  (at level 50)
  : cat_scope.



(** ** Pairing Laws for Chosen Products

    Assume chosen binary products in [C]. Derive the projection equations,
    pairing with composites, extensionality and the symmetry comparison. *)

(** ** 选定积的配对定律

    假定 [C] 具有选定二元积，导出投影方程、配对与复合的相容性、外延性及交换比较。 *)

Section Product.
Context {C : Cat} `{HP : !HasProduct C}.

(** The first projection of a pairing is its first component. *)

(** 配对的第一投影是其第一分量。 *)

Proposition product_β1 {X Y Z : C}
    (f : Hom Z X) (g : Hom Z Y)
  : π1 ∘ ⟨f,g⟩ ≈ f.
Proof.
  pose (AP := product_pair_unique Z f g).
  destruct AP as [[H1 _] _].
  auto.
Qed.

(** The second projection of a pairing is its second component. *)

(** 配对的第二投影是其第二分量。 *)

Proposition product_β2 {X Y Z : C}
    (f : Hom Z X) (g : Hom Z Y)
  : π2 ∘ ⟨f,g⟩ ≈ g.
Proof.
  pose (AP := product_pair_unique Z f g).
  destruct AP as [[_ H2] _].
  auto.
Qed.

(** Project a precomposed pairing without distributing the composition
    into both branches. *)

(** 对预合成的配对取投影，无需把合成分配到两个分支。 *)

Lemma product_comp_β1 {X Y Z W : C}
    (f : Hom Z X) (g : Hom Z Y) (h : Hom W Z)
  : π1 ∘ (⟨f,g⟩ ∘ h) ≈ f ∘ h.
Proof. rewrite <- comp_assoc, product_β1. reflexivity. Qed.

Lemma product_comp_β2 {X Y Z W : C}
    (f : Hom Z X) (g : Hom Z Y) (h : Hom W Z)
  : π2 ∘ (⟨f,g⟩ ∘ h) ≈ g ∘ h.
Proof. rewrite <- comp_assoc, product_β2. reflexivity. Qed.

(** Precomposition distributes over pairing. *)

(** 预合成分配到配对的两个分量。 *)

Lemma product_comp_r {X Y Z W : C}
    (f : Hom Z X) (g : Hom Z Y) (h : Hom W Z)
  : ⟨f , g⟩ ∘ h ≈ ⟨f ∘ h , g ∘ h⟩.
Proof.
  apply product_pair_unique.
  split.
  - apply product_comp_β1.
  - apply product_comp_β2.
Qed.

(** Every map into a product is the pairing of its projections. *)

(** 指向积的每条映射都是其投影的配对。 *)

Lemma product_η {X Y Z : C} (h : Hom Z (X × Y))
  : h ≈ ⟨ π1 ∘ h , π2 ∘ h ⟩.
Proof.
  apply product_pair_unique; split; cato.
Qed.

(** Interchange the factors of a selected binary product by an isomorphism. *)

(** 通过同构交换选定二元积的因子。 *)

Lemma product_comm {X Y : C}
  : X × Y ≅ Y × X.
Proof.
  exists ⟨π2, π1⟩, ⟨π2, π1⟩.
  simpl. split.
  - rewrite product_comp_r.
    rewrite product_β1.
    rewrite product_β2.
    symmetry.
    apply product_pair_unique.
    split; cato.
  - rewrite product_comp_r.
    rewrite product_β1.
    rewrite product_β2.
    symmetry.
    apply product_pair_unique.
    split; cato.
Qed.

End Product.

Hint Resolve product_universal : cat.
Hint Resolve product_β1 : cat.
Hint Resolve product_β2 : cat.

Hint Rewrite @product_β1 : cat.
Hint Rewrite @product_β2 : cat.



(** ** Mapping Both Factors of a Product

    Fix chosen binary products in [C]. Pair the two component maps to define
    the induced arrow between products. *)

(** ** 同时映射积的两个因子

    固定 [C] 的选定二元积，将两个分量映射配对，定义积之间的诱导箭头。 *)

Section Cross.
Context {C : Cat} `{H : !HasProduct C}.

(** Apply one arrow to each factor of a binary product. *)

(** 分别将一条箭头作用于二元积的各因子。 *)

Definition cross {X Y X' Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : Hom (X × Y) (X' × Y')
  := ⟨ f ∘ π1 , g ∘ π2 ⟩.

Opaque cross.

End Cross.

Notation "f '×' g" := (cross f g)
  (at level 41, right associativity)
  : hom_scope.



(** ** Functorial Laws for Product Maps

    Continue with chosen binary products in [C]. Prove that the two-factor map
    is respectful and preserves identities and composition, and relate it to
    pairing. *)

(** ** 积上映射的函子律

    继续使用 [C] 的选定二元积，证明双因子映射保相等、保持恒等和复合，并给出它与配对的关系。 *)

Section Cross.
Context {C : Cat} `{HP : !HasProduct C}.

(** A componentwise product map is determined by its two projections. *)

(** 逐分量积映射由两个投影确定。 *)

Lemma cross_η {X Y X' Y' : C} (f : Hom X X') (g : Hom Y Y')
  : f × g ≈ ⟨ f ∘ π1 , g ∘ π2 ⟩.
Proof. cato. Qed.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance cross_proper {X Y X' Y' : C}
  : Proper (≈[X, X'] ==> ≈[Y, Y']
        ==> ≈[X × Y, X' × Y'])
      cross.
Proof.
  intros f f' Hf g g' Hg. rewrite !cross_η, Hf, Hg. reflexivity.
Qed.

(** Compatibility with identities for [cross]. *)

(** [cross] 与恒等的相容性。 *)

Lemma cross_id {X Y : C}
  : (id[X]) × (id[Y]) ≈ id.
Proof.
  rewrite cross_η, !comp_id_l. symmetry.
  apply product_pair_unique. split; apply comp_id_r.
Qed.

(** Compatibility with composition for [cross]. *)

(** [cross] 与复合的相容性。 *)

Lemma cross_comp {X Y X' Y' X'' Y'' : C}
    (f' : Hom X' X'') (g' : Hom Y' Y'')
    (f : Hom X X') (g : Hom Y Y')
  : (f' ∘ f) × (g' ∘ g) ≈ (f' × g') ∘ (f × g).
Proof.
  rewrite !cross_η, product_comp_r.
  rewrite !comp_assoc, product_β1, product_β2.
  reflexivity.
Qed.

(** Independent actions on the two factors commute. *)

(** 两个因子上的独立作用彼此交换。 *)

Lemma cross_exchange {X X' Y Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : (id × g) ∘ (f × id) ≈ (f × id) ∘ (id × g).
Proof.
  rewrite <- !cross_comp, !comp_id_l, !comp_id_r. reflexivity.
Qed.

(** Postcomposition by a product map acts on both pairing components. *)

(** 积映射的后合成分别作用于配对的两个分量。 *)

Lemma product_comp_l {X Y X' Y' Z : C}
    (f : Hom Z X) (g : Hom Z Y)
    (f' : Hom X X') (g' : Hom Y Y')
  : (f' × g') ∘ ⟨f , g⟩ ≈ ⟨f' ∘ f , g' ∘ g⟩.
Proof.
  apply product_pair_unique.
  split.
  - rewrite <- comp_assoc.
    rewrite cross_η.
    rewrite product_β1.
    rewrite comp_assoc.
    rewrite product_β1.
    cato.
  - rewrite <- comp_assoc.
    rewrite cross_η.
    rewrite product_β2.
    rewrite comp_assoc.
    rewrite product_β2.
    cato.
Qed.

End Cross.



(** ** Products with a Terminal Object

    Assume chosen terminal and binary product structures in [C]. Show that
    multiplying by the terminal object on either side gives an isomorphic
    object. *)

(** ** 与终对象的积

    假定 [C] 具有选定终对象和二元积，证明左右任一侧与终对象取积均得到同构对象。 *)

Section Product.
Context {C : Cat}.
Context `{HT : !HasTerminal C}.
Context `{HP : !HasProduct C}.

(** The product with a terminal object on the left is isomorphic to the
    object. *)

(** 左侧与终对象取积同构于原对象。 *)

Theorem term_prod_id_l {X : C}
  : 1 × X ≅ X.
Proof.
  exists π2, ⟨!,id⟩; simpl.
  split.
  - rewrite product_comp_r.
    rewrite term_η.
    rewrite comp_id_l.
    symmetry.
    apply product_pair_unique.
    split; cato.
  - cato.
Qed.

(** The product with a terminal object on the right is isomorphic to the
    object. *)

(** 右侧与终对象取积同构于原对象。 *)

Theorem term_prod_id_r {X : C}
  : X × 1 ≅ X.
Proof.
  rewrite product_comm.
  apply term_prod_id_l.
Qed.

(** The terminal arrow on the terminal object is its identity. *)

(** 终对象上的终箭头就是其恒等态射。 *)

Example term_1_1 {X : C}
  : (X × 1) × 1 ≅ X.
Proof.
  rewrite term_prod_id_r.
  rewrite term_prod_id_r.
  reflexivity.
Qed.

End Product.

(** The chosen product is functorial in both arguments. *)

(** 选定积在两个参数上都具有函子性。 *)

Program Definition ProductF {C : Cat} `{HP : !HasProduct C}
  : Fct (C ×C C) C
  := MakeFct
    {|fobj p := (fst p × snd p)%ob
    ; fmap X Y f := (fst f × snd f)%hom
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros [f g] [f' g'] [Hf Hg]. apply cross_proper; assumption.
Qed.
Next Obligation. apply cross_id. Qed.
Next Obligation. apply cross_comp. Qed.

(** The product functor with its left factor fixed. *)

(** 固定左因子的积函子。 *)

Definition ProductLF {C : Cat}
    `{HP : !HasProduct C} (X : C)
  : Fct C C
  := AtLF (@ProductF C HP) X.

Notation "'(' X '×-)'" := (ProductLF X)
  (at level 0, format "( X  ×-)")
  : cat_scope.

(** The product functor with its right factor fixed. *)

(** 固定右因子的积函子。 *)

Definition ProductRF {C : Cat}
    `{HP : !HasProduct C} (X : C)
  : Fct C C
  := AtRF ProductF X.

Notation "'(-×' X ')'" := (ProductRF X)
  (at level 0, format "(-×  X )")
  : cat_scope.
