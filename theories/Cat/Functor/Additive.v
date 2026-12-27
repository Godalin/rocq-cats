From Cats Require Export
  Cat.Additive
  Cat.Functor.Cartesian.
From Cats.Set.Category Require Import Hom.

(** * Characterizations of Additive Functors

    Between preadditive categories, preservation of binary
    products suffices whenever the source has them. We work
    with the image cones, so the target needs no chosen limits. *)

(** * 加性函子的刻画

    在预加范畴之间，只要源范畴有二元积，保持二元积就足以
    推出加性。直接使用像锥，无需在目标范畴中选定极限。 *)

(** ** Zero Morphisms and Biproduct Equations

    A map of hom-groups preserving addition preserves zero
    by cancellation. This step uses no composition laws. *)

(** ** 零态射与双积等式

    在态射群之间保持加法的映射由消去律保持零元，
    这一步不涉及复合律。 *)

Section AdditiveMaps.
Context {C D : Cat} `{!HasHomAddition C} `{!HasHomAddition D}.

(** Passing to opposites just exchanges the two endpoints. *)

(** 取反只交换态射的两个端点。 *)

Lemma additive_iff_op (F : Fct C D)
  : IsAdditiveF F ↔ IsAdditiveF (F^opF).
Proof.
  split; intro H; constructor; intros X Y f g.
  - exact (@fmap_add C D _ _ F H Y X f g).
  - exact (@fmap_add (C^op) (D^op) _ _ (F^opF) H Y X f g).
Qed.

Context {F : Fct C D} `{!IsAdditiveF F}.

#[global, program]
Instance fmap_resp_IsMagmaMap {X Y : C}
  : IsMagmaMap (HomGroup X Y) (HomGroup (F X) (F Y))
      (fmap_resp F)
  := {|map_bop := fmap_add|}.

Lemma fmap_zero {X Y : C}
  : fmap F (@hom_zero C _ X Y) ≈ 0ₕ.
Proof.
  exact (@additive_zero (HomGroup X Y) (HomGroup (F X) (F Y))
    (fmap_resp F) _).
Qed.

(** Mapping the five equations uses only functoriality and
    additivity on hom-sets. *)

(** 映射五条双积等式只依赖函子律与态射上的加性。 *)

Lemma fmap_biprod
    {X Y P : C} {p : Hom P X} {q : Hom P Y}
    {i : Hom X P} {j : Hom Y P} (H : is_biprod p q i j)
  : is_biprod (fmap F p) (fmap F q) (fmap F i) (fmap F j).
Proof.
  destruct H as [[A B] [[E G] S]].
  repeat split; rewrite <- !fmap_comp.
  - rewrite A. apply fmap_id.
  - rewrite B. apply fmap_zero.
  - rewrite E. apply fmap_zero.
  - rewrite G. apply fmap_id.
  - rewrite <- fmap_add, S. apply fmap_id.
Qed.

End AdditiveMaps.

(** ** From Additivity to Finite Products

    The identity on the image of a terminal object is zero.
    Bilinearity in the target then forces every incoming
    arrow to vanish. *)

(** ** 从加性得到有限积保持性

    终对象的像上的恒等态射是零态射。由目标范畴的复合双线性，
    所有指向该像的态射都是零态射。 *)

Definition additive_preserves_terminal {C D : Cat}
    `{!HasHomAddition C} `{!HasPreadditive D} `{!HasTerminal C}
    {F : Fct C D} `{!IsAdditiveF F}
  : PreservesTerminal F.
Proof.
  constructor. intro X. exists 0ₕ. split; [exact I |].
  intros f _.
  assert (H : id[F 1] ≈ 0ₕ).
  { transitivity (fmap F id[1]).
    - symmetry. apply fmap_id.
    - rewrite (terminal_id_zero terminal_universal).
      apply fmap_zero. }
  rewrite <- (comp_id_l f), H. apply hom_zero_comp.
Defined.

(** Use the images of the injections to construct the pairing. *)

(** 利用注入的像构造配对。 *)

Definition additive_preserves_product {C D : Cat}
    `{!HasPreadditive C} `{!HasPreadditive D} `{!HasProduct C}
    {F : Fct C D} `{!IsAdditiveF F}
  : PreservesProduct F.
Proof.
  constructor. intros X Y.
  exact (biprod_is_product (fmap_biprod product_is_biprod)).
Defined.

(** ** Recovering Addition from Products

    For each [X], the image of its square admits an arrow from
    [F X] with coordinates [id] and [0ₕ]. Postcomposing either
    projection with a zero map in the source gives the same
    arrow. Its image evaluated on this pair gives [fmap F 0ₕ]
    in one coordinate and zero in the other. *)

(** ** 从积恢复加法

    取从 [F X] 到 [X] 的平方的像、坐标为恒等与零的态射。
    在源范畴中分别将两个投影与同一零态射复合，结果相等。
    将等式送入目标范畴，再预合成上述态射，就得到保零性。 *)

Section SumsFromProducts.
Context {C D : Cat} `{!HasPreadditive C} `{!HasPreadditive D}
  `{!HasProduct C} {F : Fct C D} `{!PreservesProduct F}.

Lemma product_fmap_zero {X Y : C}
  : fmap F (@hom_zero C _ X Y) ≈ 0ₕ.
Proof.
  destruct (fct_product (F := F) X X (F X) id 0ₕ) as [k H].
  destruct (this H) as [L R].
  assert (E : (@hom_zero C _ X Y) ∘ π1[X,X] ≈ 0ₕ ∘ π2[X,X]).
  { rewrite !hom_zero_comp. reflexivity. }
  transitivity (fmap F (@hom_zero C _ X Y ∘ π1[X,X]) ∘ k).
  - rewrite fmap_comp, comp_assoc, L. symmetry. apply comp_id_r.
  - rewrite E, fmap_comp, comp_assoc, R. apply comp_hom_zero.
Qed.

(** The two projections determine the image of a pairing. *)

(** 两个投影确定配对的像。 *)

Lemma fmap_pair_sum {X Y Z : C} (f : Hom Z X) (g : Hom Z Y)
  : fmap F ⟨f,g⟩
    ≈ fmap F biprod_inl ∘ fmap F f +ₕ fmap F biprod_inr ∘ fmap F g.
Proof.
  destruct (fct_product (F := F) X Y (F Z) (fmap F f) (fmap F g))
    as [h H].
  transitivity h.
  - apply (that H). split; rewrite <- fmap_comp.
    + rewrite product_β1. reflexivity.
    + rewrite product_β2. reflexivity.
  - symmetry. apply (that H). unfold biprod_inl, biprod_inr.
    split; rewrite comp_add_l, <- !comp_assoc, <- !fmap_comp.
    + rewrite !product_β1, comp_id_l, hom_zero_comp.
      rewrite product_fmap_zero. apply hom_add_zero_r.
    + rewrite !product_β2, comp_id_l, hom_zero_comp.
      rewrite product_fmap_zero. apply hom_add_zero_l.
Qed.

(** Compose the pairing with the codiagonal to recover the sum. *)

(** 将配对与余对角复合，恢复态射的和。 *)

Lemma product_is_additive : IsAdditiveF F.
Proof.
  constructor. intros X Y f g.
  assert (E : f +ₕ g ≈ biprod_copair id[Y] id[Y] ∘ ⟨f,g⟩).
  { unfold biprod_copair.
    rewrite !comp_id_l, comp_add_r, product_β1, product_β2.
    reflexivity. }
  rewrite E, fmap_comp, fmap_pair_sum, comp_add_l.
  rewrite <- !comp_assoc, <- !fmap_comp.
  rewrite biprod_copair_l, biprod_copair_r, !comp_id_l.
  reflexivity.
Qed.

End SumsFromProducts.

(** ** Equivalent Conditions

    Keep both implications explicit. Registering both as
    instances would make each search depend on itself. *)

(** ** 等价条件

    两个方向均显式使用，以免实例搜索循环。 *)

Section Criteria.
Context {C D : Cat} `{!HasPreadditive C} `{!HasPreadditive D}
  (F : Fct C D).

Theorem additive_iff_product `{!HasProduct C}
  : IsAdditiveF F ↔ PreservesProduct F.
Proof.
  split.
  - intro H. exact additive_preserves_product.
  - intro H. exact product_is_additive.
Defined.

(** With a chosen terminal object this gives finite products. *)

(** 若另有选定的终对象，就得到保持有限积的刻画。 *)

Theorem additive_iff_cart `{!HasCart C}
  : IsAdditiveF F ↔ IsCartF F.
Proof.
  split.
  - intro H. constructor.
    + exact additive_preserves_terminal.
    + exact additive_preserves_product.
  - intro H. exact product_is_additive.
Defined.

(** Test the equations on the chosen binary biproducts. *)

(** 在选定的二元双积上检验双积等式。 *)

Theorem additive_iff_biprod `{!HasProduct C}
  : IsAdditiveF F ↔ ∀ X Y : C,
      is_biprod (fmap F π1[X,Y]) (fmap F π2[X,Y])
        (fmap F biprod_inl) (fmap F biprod_inr).
Proof.
  split.
  - intros H X Y. apply fmap_biprod. apply product_is_biprod.
  - intro H. apply (snd additive_iff_product).
    constructor. intros X Y.
    exact (biprod_is_product (H X Y)).
Qed.

End Criteria.

(** ** Coproducts by Duality

    Apply the product criteria to the opposite functor.
    The chosen coproducts need not come from products. *)

(** ** 通过对偶刻画余积保持性

    对反函子应用积的判据。选定的余积无需由积构造。 *)

Section DualCriteria.
Context {C D : Cat} `{!HasPreadditive C} `{!HasPreadditive D}
  (F : Fct C D).

Theorem additive_iff_coproduct `{!HasCoproduct C}
  : IsAdditiveF F ↔ PreservesProduct (F^opF).
Proof.
  pose (A := additive_iff_op F).
  pose (B := additive_iff_product (F^opF)).
  exact ((λ H, fst B (fst A H)), (λ H, snd A (snd B H))).
Defined.

(** Include the empty coproduct via the opposite terminal object. *)

(** 通过反范畴的终对象纳入空余积。 *)

Theorem additive_iff_finite_coproducts
    `{!HasInitial C} `{!HasCoproduct C}
  : IsAdditiveF F ↔ IsCartF (F^opF).
Proof.
  pose (A := additive_iff_op F).
  pose (B := additive_iff_cart (F^opF)).
  exact ((λ H, fst B (fst A H)), (λ H, snd A (snd B H))).
Defined.

End DualCriteria.
