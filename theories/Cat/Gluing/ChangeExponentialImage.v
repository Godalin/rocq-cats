From Cats Require Export
  Cat.Gluing.ChangeExponential.
From Cats Require Import
  Cat.Core
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Transport
  Cat.Comma.Isomorphism
  Cat.Functor.Exponential
  Cat.Pullback
  Cat.Gluing.ChangeProduct.

(** * The Actual Image of a Gluing Exponential

    The changed source object has base [H (B ^ A)], while the transported
    target candidate has base [H B ^ H A]. Compare them by identity on the
    left and the base exponential comparison on the right. Evaluation and
    transposition commute with this map before any invertibility input. *)

(** * 粘合指数的实际像

    变化后的来源对象以 [H (B ^ A)] 为基，运输后的目标候选则以 [H B ^ H A]
    为基。左侧用恒等、右侧用基指数比较来连接两者；在给出可逆性之前，
    求值与转置便与此映射相容。 *)

(** Read the inverse product law with an abstract isomorphism before
    applying it to the chosen Gluing comparison. This avoids normalizing
    the stored inverse computation while projecting its proof fields. *)

(** 先对抽象同构读取逆积定律，再应用于选定的粘合比较，避免投影证明字段时
    归约所存的逆计算。 *)

Local Lemma product_inverse_r {A : Cat} `{PA : !HasProduct A}
    {U V : A} (i : U ≅ V) (W : A)
  : (i.1 × id[W]) ∘ (i.2.1 × id[W]) ≈ id.
Proof. exact (snd (product_iso i (@iso_refl A W)).2.2). Qed.

(** ** Endpoint Product Comparisons

    Fix products and exponentials in the four categories and binary-product
    preservation by both interpretations and both model changes. Use the
    original Gluing choices throughout; no terminal choice is needed. *)

(** ** 端点积比较

    固定四个范畴中的积与指数，及两个解释与两个模型变化的二元积保持性。
    始终使用原有粘合选择，不需要终对象选择。 *)

Section GluingExponentialImage.
Context {C D C' D' : Cat}.
Context {F : Fct C D} {F' : Fct C' D'}.
Context (H : Fct C C') (K : Fct D D').
Context (α : (K ∘F F) ⇒ (F' ∘F H)).
Context `{PC : !HasProduct C} `{EC : !HasExponential PC}
    `{PD : !HasProduct D} `{ED : !HasExponential PD}
    `{PC' : !HasProduct C'} `{EC' : !HasExponential PC'}
    `{PD' : !HasProduct D'} `{ED' : !HasExponential PD'}.
Context (source : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (interpretation : ∀ A B : C',
    is_product (F' A) (F' B) (F' ((A × B)%ob)) (fmap F' π1) (fmap F' π2)).
Context (base : ∀ A B : C,
    is_product (H A) (H B) (H ((A × B)%ob)) (fmap H π1) (fmap H π2)).
Context (target : ∀ U V : D,
    is_product (K U) (K V) (K ((U × V)%ob)) (fmap K π1) (fmap K π2)).
Let PG := Gluing_HasProduct F source.
Let PG' := Gluing_HasProduct F' interpretation.
Local Existing Instance PG.
Local Existing Instance PG'.
Let changes_products := gluing_change_product H K α source base target
    (λ A B, preserved_product_cone F' interpretation (base A B)).

(** The left projection reads the endpoint inverse product comparison.
    The chosen Gluing mediator is compared by its projection equations. *)

(** 左投影读取端点的逆积比较；通过投影方程比较选定的粘合中介。 *)

Lemma gluing_change_product_inv_left (Z W : Gluing F)
  : comma_left (preserved_product_inv (GluingChangeF H K α)
      changes_products Z W) ≈
      preserved_product_inv K target (comma_left_ob Z) (comma_left_ob W).
Proof.
  apply (product_cone_ext (target (comma_left_ob Z) (comma_left_ob W))).
  - transitivity (@Cats.Cat.Product.Core.π1 D' PD'
      (K (comma_left_ob Z)) (K (comma_left_ob W))).
    + exact (fst (fst (preserved_product_inv_β (GluingChangeF H K α)
        changes_products Z W))).
    + symmetry. exact (fst (preserved_product_inv_β K target _ _)).
  - transitivity (@Cats.Cat.Product.Core.π2 D' PD'
      (K (comma_left_ob Z)) (K (comma_left_ob W))).
    + exact (fst (snd (preserved_product_inv_β (GluingChangeF H K α)
        changes_products Z W))).
    + symmetry. exact (snd (preserved_product_inv_β K target _ _)).
Qed.

(** The base projection reads the inverse comparison chosen by [H]. *)

(** 基投影读取 [H] 所选的逆比较。 *)

Lemma gluing_change_product_inv_right (Z W : Gluing F)
  : comma_right (preserved_product_inv (GluingChangeF H K α)
      changes_products Z W) ≈
      preserved_product_inv H base (comma_right_ob Z) (comma_right_ob W).
Proof.
  apply (product_cone_ext (base (comma_right_ob Z) (comma_right_ob W))).
  - transitivity (@Cats.Cat.Product.Core.π1 C' PC'
      (H (comma_right_ob Z)) (H (comma_right_ob W))).
    + exact (snd (fst (preserved_product_inv_β (GluingChangeF H K α)
        changes_products Z W))).
    + symmetry. exact (fst (preserved_product_inv_β H base _ _)).
  - transitivity (@Cats.Cat.Product.Core.π2 C' PC'
      (H (comma_right_ob Z)) (H (comma_right_ob W))).
    + exact (snd (snd (preserved_product_inv_β (GluingChangeF H K α)
        changes_products Z W))).
    + symmetry. exact (snd (preserved_product_inv_β H base _ _)).
Qed.

(** ** Comparing the Two Representing Objects

    Fix glued objects and one left vertex with its base leg. No pullback
    property, boundary inverse or exponential-preservation input is used
    to construct their comparison square. *)

(** ** 比较两个表示对象

    固定粘合对象、一个左顶点及其基锥腿。构造比较方形时不使用拉回性质、
    边界逆或指数保持性输入。 *)

Context (X Y : Gluing F) (E : D)
    (p : Hom E (comma_left_ob Y ^ comma_left_ob X))
    (q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob))).

(** The actual image maps to the candidate by identity on [K E] and the
    base comparison. The comma presentation's stored identity is retained. *)

(** 实际像通过 [K E] 上的恒等及基比较映到候选，并保留逗号表示中保存的恒等。 *)

Program Definition GluingExpImageM
  : Hom (GluingChangeF H K α (GluingExp F X Y E q))
      (GluingExp F' (GluingChangeF H K α X) (GluingChangeF H K α Y)
        (K E) (gluing_change_exp_right H K α base X Y ∘ fmap K q))
  :=
  {|CommaHom_commaSides :=
    {|comma_left := id
    ; comma_right := exp_cmp H base (comma_right_ob X) (comma_right_ob Y)
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation.
  rewrite !comp_id_r. unfold gluing_change_exp_right.
  symmetry. apply comp_assoc.
Qed.

(** ** Evaluation on Supplied Candidate Pullbacks

    Supply a source pullback and a target pullback on the compared legs.
    Their evaluations commute with the actual image comparison. The target
    pullback can be supplied directly; no invertibility is required here. *)

(** ** 给定候选拉回上的求值

    给出来源拉回以及比较后锥腿上的目标拉回，则两者求值与实际像比较交换。
    目标拉回可以直接给出；此处不要求任何可逆性。 *)

Context (original : is_pullback (gluing_exp_result F X Y)
    (gluing_exp_base F source X Y) E p q).
(** Keep the source cone fixed and vary only the supplied target
    pullback property for the compared legs. *)

(** 固定来源锥，只改变比较后锥腿上给定的目标拉回性质。 *)

Section CandidateEvaluation.
Context (changed : is_pullback
    (gluing_exp_result F' (GluingChangeF H K α X) (GluingChangeF H K α Y))
    (gluing_exp_base F' interpretation
      (GluingChangeF H K α X) (GluingChangeF H K α Y))
    (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
    (gluing_change_exp_right H K α base X Y ∘ fmap K q)).

(** The comparison intertwines the target evaluation and the mapped
    source evaluation through the same selected inverse product map. *)

(** 比较使目标求值与来源求值的像通过同一选定逆积映射相容。 *)

Lemma gluing_exp_image_eval
  : gluing_eval F' interpretation
        (GluingChangeF H K α X) (GluingChangeF H K α Y)
        (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
        (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed ∘
      (GluingExpImageM × id[GluingChangeF H K α X]) ≈
      fmap (GluingChangeF H K α) (gluing_eval F source X Y E p q original) ∘
        preserved_product_inv (GluingChangeF H K α) changes_products
          (GluingExp F X Y E q) X.
Proof.
  split.
  - cbn [comma_left CommaHom_commaSides fmap Gluing Comma
      comp cat_comp Cat_hasCat
      comma_comp gluing_eval GluingChangeF CommaChangeF comma_change_map].
    rewrite gluing_cross_left.
    etransitivity; [| apply comp_proper; [reflexivity | symmetry;
      exact (gluing_change_product_inv_left (GluingExp F X Y E q) X)]].
    change ((eval[K (comma_left_ob X), K (comma_left_ob Y)] ∘
      ((gluing_change_exp_left K target X Y ∘ fmap K p) × id[K (comma_left_ob X)])) ∘
      (id[K E] × id[K (comma_left_ob X)]) ≈
      fmap K (eval[comma_left_ob X, comma_left_ob Y] ∘
        (p × id[comma_left_ob X])) ∘
      preserved_product_inv K target E (comma_left_ob X)).
    rewrite cross_id, comp_id_r.
    unfold gluing_change_exp_left.
    rewrite (fmap_comp (IsFct := isFct K)), comp_assoc.
    pose proof (preserved_product_inv_natural K target
      p id[comma_left_ob X]) as N.
    rewrite (fmap_id (IsFct := isFct K)) in N.
    rewrite N.
    rewrite <- !comp_assoc, <- exp_cmp_eval, comp_assoc,
      <- cross_comp, comp_id_l. reflexivity.
  - cbn [comma_right CommaHom_commaSides fmap Gluing Comma
      comp cat_comp Cat_hasCat
      comma_comp gluing_eval GluingChangeF CommaChangeF comma_change_map].
    rewrite gluing_cross_right.
    etransitivity; [| apply comp_proper; [reflexivity | symmetry;
      exact (gluing_change_product_inv_right (GluingExp F X Y E q) X)]].
    apply exp_cmp_eval.
Qed.

(** Use the contextual equations without reducing the saved source
    computations; restore their transparency immediately after this proof. *)

(** 使用上下文方程而不归约所存来源计算；在此证明之后立即恢复透明性。 *)

Local Opaque gluing_eval gluing_curry.

(** The image comparison sends the source transpose to the selected
    target transpose of the mapped arrow. This is a contextual equation,
    using only the preceding evaluation law and generic product naturality. *)

(** 像比较将来源转置送到所选的像箭头目标转置。这是上下文方程，只使用前述
    求值律及一般的积自然性。 *)

Lemma gluing_exp_image_curry {Z : Gluing F}
    (f : Hom (Z × X) Y)
  : GluingExpImageM ∘ fmap (GluingChangeF H K α)
      (gluing_curry F source X Y E p q original f) ≈
      gluing_curry F' interpretation
        (GluingChangeF H K α X) (GluingChangeF H K α Y)
        (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
        (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed
        (fmap (GluingChangeF H K α) f ∘
          preserved_product_inv (GluingChangeF H K α) changes_products Z X).
Proof.
  apply (gluing_exp_unique F' interpretation
    (GluingChangeF H K α X) (GluingChangeF H K α Y)
    (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
    (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed).
  transitivity ((gluing_eval F' interpretation
    (GluingChangeF H K α X) (GluingChangeF H K α Y)
    (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
    (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed ∘
    (GluingExpImageM × id[GluingChangeF H K α X])) ∘
    (fmap (GluingChangeF H K α)
      (gluing_curry F source X Y E p q original f) ×
      id[GluingChangeF H K α X])).
  - rewrite comp_assoc, <- cross_comp, comp_id_l. reflexivity.
  - rewrite gluing_exp_image_eval.
    transitivity (fmap (GluingChangeF H K α)
      (gluing_eval F source X Y E p q original) ∘
      (preserved_product_inv (GluingChangeF H K α) changes_products
        (GluingExp F X Y E q) X ∘
        (fmap (GluingChangeF H K α)
          (gluing_curry F source X Y E p q original f) ×
          id[GluingChangeF H K α X]))).
    + apply comp_assoc.
    + pose proof (preserved_product_inv_natural (GluingChangeF H K α)
        changes_products (gluing_curry F source X Y E p q original f) id[X]) as N.
      rewrite (fmap_id (IsFct := isFct (GluingChangeF H K α))) in N.
      rewrite <- N, <- comp_assoc,
        <- (fmap_comp (IsFct := isFct (GluingChangeF H K α))), gluing_exp_β.
      reflexivity.
Qed.

Local Transparent gluing_eval gluing_curry.

(** ** Invertible Base Comparison and Actual Image Universality

    Only the base comparison must be invertible to compare the two glued
    objects. The target pullback is still an independent input; transport
    of its exponential universal property uses the general apex theorem. *)

(** ** 可逆基比较与实际像泛性质

    比较两个粘合对象时，只需基比较可逆。目标拉回仍是独立输入；其指数泛性质
    的运输复用一般的顶点定理。 *)

Context (comparison : is_iso (exp_cmp H base
    (comma_right_ob X) (comma_right_ob Y))).

(** Apply the integrated componentwise comma criterion. The left inverse
    is identity and the right inverse is the one explicitly supplied. *)

(** 应用已集成的逐分量逗号判据；左逆为恒等，右逆为显式给定的逆。 *)

Definition gluing_exp_image_iso
  : is_iso GluingExpImageM
  := comma_is_iso GluingExpImageM (@iso_refl D' (K E)).2 comparison.

(** During the following contextual proofs, keep the supplied computations
    opaque to avoid reducing their stored universal witnesses. Transparency
    is restored before exposing the construction to consumers. *)

(** 以下上下文证明暂时将给定计算保持不透明，避免归约其保存的泛见证；向客户
    暴露构造之前会恢复透明性。 *)

Local Opaque gluing_eval preserved_product_inv
  GluingExpImageM gluing_exp_image_iso.

(** The inverse comparison recovers target evaluation from mapped source
    evaluation. The forward equation and inverse laws suffice. *)

(** 逆比较从来源求值的像恢复目标求值；正向方程与互逆律已经足够。 *)

Lemma gluing_exp_image_eval_inv
  : (fmap (GluingChangeF H K α) (gluing_eval F source X Y E p q original) ∘
      preserved_product_inv (GluingChangeF H K α) changes_products
        (GluingExp F X Y E q) X) ∘
      (gluing_exp_image_iso.1 × id[GluingChangeF H K α X]) ≈
      gluing_eval F' interpretation
        (GluingChangeF H K α X) (GluingChangeF H K α Y)
        (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
        (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed.
Proof.
  rewrite <- gluing_exp_image_eval.
  transitivity (gluing_eval F' interpretation
    (GluingChangeF H K α X) (GluingChangeF H K α Y)
    (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
    (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed ∘
    ((GluingExpImageM × id[GluingChangeF H K α X]) ∘
      (gluing_exp_image_iso.1 × id[GluingChangeF H K α X]))).
  - apply comp_assoc.
  - transitivity (gluing_eval F' interpretation
      (GluingChangeF H K α X) (GluingChangeF H K α Y)
      (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
      (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed ∘ id).
    + apply comp_proper; [reflexivity |].
      exact (product_inverse_r (GluingExpImageM; gluing_exp_image_iso)
        (GluingChangeF H K α X)).
    + apply comp_id_r.
Qed.

(** The actual changed source object, with mapped evaluation and the
    selected inverse product map, represents the target exponential. *)

(** 实际变化后的来源对象配备求值的像与选定逆积映射，表示目标指数。 *)

Definition gluing_exp_image_universal
  : @is_exp (Gluing F') PG'
      (GluingChangeF H K α X) (GluingChangeF H K α Y)
      (GluingChangeF H K α (GluingExp F X Y E q))
      (fmap (GluingChangeF H K α) (gluing_eval F source X Y E p q original) ∘
        preserved_product_inv (GluingChangeF H K α) changes_products
          (GluingExp F X Y E q) X)
  := exp_apex_iso (gluing_exp_universal F' interpretation
      (GluingChangeF H K α X) (GluingChangeF H K α Y)
      (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
      (gluing_change_exp_right H K α base X Y ∘ fmap K q) changed)
      (@iso_symm (Gluing F') _ _ (GluingExpImageM; gluing_exp_image_iso))
      (fmap (GluingChangeF H K α) (gluing_eval F source X Y E p q original) ∘
        preserved_product_inv (GluingChangeF H K α) changes_products
          (GluingExp F X Y E q) X) gluing_exp_image_eval_inv.

Local Transparent gluing_eval preserved_product_inv
  GluingExpImageM gluing_exp_image_iso.

End CandidateEvaluation.

(** ** From a Supplied Image Pullback

    The accepted cospan theorem supplies the target candidate from the
    particular image pullback and its three local comparison inverses.
    The separate base inverse then identifies the actual image exponential.
    No global pullback or exponential choice is added. *)

(** ** 从给定像拉回出发

    已接收的余跨度定理由特定像拉回及三个局部比较逆给出目标候选，再用独立的
    基逆识别实际像指数；不添加全局拉回或指数选择。 *)

Definition gluing_exp_image_preserved
    (image : is_pullback
      (fmap K (gluing_exp_result F X Y))
      (fmap K (gluing_exp_base F source X Y))
      (K E) (fmap K p) (fmap K q))
    (left : is_iso (gluing_change_exp_left K target X Y))
    (right : is_iso (gluing_change_exp_right H K α base X Y))
    (tip : is_iso (gluing_change_exp_tip H K α target X Y))
    (comparison : is_iso (exp_cmp H base
      (comma_right_ob X) (comma_right_ob Y)))
  : @is_exp (Gluing F') PG'
      (GluingChangeF H K α X) (GluingChangeF H K α Y)
      (GluingChangeF H K α (GluingExp F X Y E q))
      (fmap (GluingChangeF H K α) (gluing_eval F source X Y E p q original) ∘
        preserved_product_inv (GluingChangeF H K α) changes_products
          (GluingExp F X Y E q) X)
  := gluing_exp_image_universal
      (gluing_change_exp_pullback H K α source interpretation base target
        X Y E p q image left right tip) comparison.

End GluingExponentialImage.
