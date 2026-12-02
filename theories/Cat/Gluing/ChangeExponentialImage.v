From Cats Require Export
  Cat.Gluing.ChangeExponential.
From Cats Require Import
  Cat.Core
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.ExponentialComparison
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
    (q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob))).

(** The actual image maps to the candidate by identity on [K E] and the
    base comparison. The comma presentation's stored identity is retained. *)

(** 实际像通过 [K E] 上的恒等及基比较映到候选，并保留逗号表示中保存的恒等。 *)

Program Definition GluingExpImageM
  : Hom (GluingChangeF H K α (GluingExp F X Y E q))
      (GluingExp F' (GluingChangeF H K α X) (GluingChangeF H K α Y)
        (K E) (gluing_change_exp_right H K α base X Y ∘ fmap K q))
  :=
  {|comma_left := id
  ; comma_right := exp_cmp H base (comma_right_ob X) (comma_right_ob Y)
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

Context (p : Hom E (comma_left_ob Y ^ comma_left_ob X)).
Context (original : is_pullback (gluing_exp_result F X Y)
    (gluing_exp_base F source X Y) E p q).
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
  - cbn [comma_left fmap Gluing Comma comp comma_comp gluing_eval
      GluingChangeF CommaChangeF comma_change_map].
    rewrite gluing_cross_left, gluing_change_product_inv_left.
    change ((@eval D' PD' ED' (K (comma_left_ob X)) (K (comma_left_ob Y)) ∘
      (@cross D' PD' _ _ _ _
        (gluing_change_exp_left K target X Y ∘ fmap K p) id[K (comma_left_ob X)])) ∘
      (@cross D' PD' _ _ _ _ id[K E] id[K (comma_left_ob X)]) ≈ fmap K (@eval D PD ED (comma_left_ob X) (comma_left_ob Y) ∘
        (@cross D PD _ _ _ _ p id[comma_left_ob X])) ∘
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
  - cbn [comma_right fmap Gluing Comma comp comma_comp gluing_eval
      GluingChangeF CommaChangeF comma_change_map].
    rewrite gluing_cross_right, gluing_change_product_inv_right.
    apply exp_cmp_eval.
Qed.

End GluingExponentialImage.
