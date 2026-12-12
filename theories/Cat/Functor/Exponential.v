From Cats Require Export Cat.Functor.Product.
From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Isomorphism
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Functor
  Cat.Exponential.Comparison
  Cat.Exponential.Transport
  Cat.Functor.Cartesian.

(** * Exponential Comparison and Preservation

    Binary-product preservation alone transports evaluation and currying.
    The comparison criterion characterizes exponential preservation
    without requiring a chosen terminal object. *)

(** * 指数比较与保持性

    仅二元积保持性即可运输求值与柯里化。比较同构刻画指数保持性，
    无需选定终对象。 *)

Local Open Scope ob_scope.

(** ** Comparing Evaluation and Transposition

    Fix products and exponentials on each side and a functor preserving
    the chosen source product cones. Transpose the transported evaluation;
    its naturality in the context is exactly the currying comparison law. *)

(** ** 比较求值与转置

    固定两侧的积和指数，以及保持来源选定积锥的函子。将运输后的求值转置；
    它在上下文上的自然性恰好给出柯里化比较律。 *)

Section ExponentialComparison.
Context {C D : Cat} (F : Fct C D).
Context
  `{PC : !HasProduct C} `{EC : !HasExponential PC}
  `{PD : !HasProduct D} `{ED : !HasExponential PD}.
Context
  (preserves : ∀ X Y : C,
    is_product (F X) (F Y) (F (X × Y)) (fmap F π1) (fmap F π2)).

(** Curry the image evaluation after the inverse product comparison. *)

(** 将像求值与逆积比较的复合柯里化。 *)

Definition exp_cmp (X Y : C)
  : Hom (F (Y ^ X)) (F Y ^ F X)
  := ƛ (fmap F eval ∘ preserved_product_inv F preserves (Y ^ X) X).

(** Evaluation recovers the transported evaluation map. *)

(** 求值恢复运输后的求值映射。 *)

Lemma exp_cmp_eval (X Y : C)
  : eval ∘ (exp_cmp X Y × id)
    ≈ fmap F eval ∘ preserved_product_inv F preserves (Y ^ X) X.
Proof. apply exp_β. Qed.

(** Context substitution commutes with transposition through the comparison. *)

(** 经过比较时，上下文替换与转置交换。 *)

Lemma exp_cmp_curry {X Y Z : C} (f : Hom (Z × X) Y)
  : exp_cmp X Y ∘ fmap F (ƛ f)
    ≈ ƛ (fmap F f ∘ preserved_product_inv F preserves Z X).
Proof.
  unfold exp_cmp.
  rewrite <- exp_curry_comp_r. apply exp_curry_proper.
  rewrite <- (fmap_id (IsFct := isFct F) (X := X)).
  rewrite comp_assoc, <- preserved_product_inv_natural,
    <- comp_assoc, <- fmap_comp.
  pose proof (exp_β f) as Hβ.
  unfold uncurry in Hβ. rewrite Hβ. reflexivity.
Qed.

(** Argument change is contravariant and result change covariant, with
    their original arrow actions retained on either side. *)

(** 参数变换反变而结果变换协变，两侧均保留原有箭头作用。 *)

Lemma exp_cmp_natural {X X' Y Y' : C}
    (u : Hom X' X) (v : Hom Y Y')
  : exp_cmp X' Y' ∘ fmap F (v ^ u)
    ≈ (fmap F v ^ fmap F u) ∘ exp_cmp X Y.
Proof.
  unfold exp_dimap at 1. rewrite exp_cmp_curry.
  symmetry. apply exp_curry_unique.
  change (uncurry ((fmap F v ^ fmap F u) ∘ exp_cmp X Y)
    ≈ fmap F (v ∘ eval ∘ (id × u))
      ∘ preserved_product_inv F preserves (Y ^ X) X').
  rewrite exp_uncurry_dimap.
  unfold uncurry. rewrite exp_cmp_eval.
  pose proof (preserved_product_inv_natural F preserves id[Y ^ X] u) as HP.
  rewrite (fmap_id (IsFct := isFct F)) in HP.
  rewrite !fmap_comp, !comp_assoc, HP. reflexivity.
Qed.

(** ** Recognizing Exponential Preservation

    The canonical comparison is invertible exactly when mapped evaluation,
    after the selected inverse product comparison, represents the target
    exponential. This criterion needs only binary products and exponentials;
    no terminal object or cartesian-preservation class is assumed. *)

(** ** 识别指数保持性

    规范比较可逆，当且仅当求值的像在选定逆积比较之后表示目标指数。此判据
    只需要二元积与指数，不假设终对象或笛卡尔保持类。 *)

Section ExponentialPreservation.
Context (X Y : C).

(** An inverse comparison gives the inverse evaluation equation. *)

(** 比较的逆给出逆向求值方程。 *)

Lemma exp_cmp_eval_inv (comparison : is_iso (exp_cmp X Y))
  : (fmap F eval ∘ preserved_product_inv F preserves (Y ^ X) X)
    ∘ (comparison.1 × id[F X])
    ≈ eval[F X,F Y].
Proof.
  rewrite <- (exp_cmp_eval X Y), comp_assoc, <- cross_comp,
    (snd comparison.2), comp_id_l, cross_id, comp_id_r. reflexivity.
Qed.

(** Transport the chosen target universal property to the actual image
    through the supplied comparison inverse. Its mediator remains data. *)

(** 沿给定比较逆将所选目标泛性质运输到实际像，泛中介仍保留为数据。 *)

Definition exp_cmp_universal (comparison : is_iso (exp_cmp X Y))
  : is_exp (F X) (F Y) (F (Y ^ X))
      (fmap F eval ∘ preserved_product_inv F preserves (Y ^ X) X)
  := exp_apex_iso exp_universal
      (iso_symm (exp_cmp X Y; comparison)) _
      (exp_cmp_eval_inv comparison).

(** Compare an image universal property with the independently selected
    target exponential. General candidate uniqueness retains its inverse. *)

(** 将像泛性质与独立选定的目标指数比较；一般候选唯一性保留其逆。 *)

Definition exp_cmp_is_iso
    (image : is_exp (F X) (F Y) (F (Y ^ X))
      (fmap F eval ∘ preserved_product_inv F preserves (Y ^ X) X))
  : is_iso (exp_cmp X Y)
  := is_iso_equiv (exp_unique_map image exp_universal)
      (exp_unique image exp_universal).2.

(** Both directions are Type-valued and retain their computational
    witnesses; the equivalence does not compare law records. *)

(** 两个方向均取值于 Type 并保留可计算见证；该等价不比较定律记录。 *)

Definition exp_cmp_iso_iff
  : is_iso (exp_cmp X Y)
    ↔ is_exp (F X) (F Y) (F (Y ^ X))
      (fmap F eval ∘ preserved_product_inv F preserves (Y ^ X) X)
  := (exp_cmp_universal, exp_cmp_is_iso).

End ExponentialPreservation.

End ExponentialComparison.

(** ** Exponential Comparisons along a Natural Transformation

    For product-preserving functors and [α : F ⇒ G], both paths go
    from [F (Y ^ X)] to [G Y ^ F X]. One changes the result along [α Y].
    The other changes the representing object along [α (Y ^ X)] and
    restricts the argument along [α X]. *)

(** ** 沿自然变换的指数比较

    给定保积函子和自然变换 [α : F ⇒ G]，两条路径都从 [F (Y ^ X)] 到
    [G Y ^ F X]。一条沿 [α Y] 改变结果，另一条先沿 [α (Y ^ X)] 改变
    表示对象，再沿 [α X] 限制参数。 *)

Section ExponentialBoundary.
Context {C D : Cat} (F G : Fct C D).
Context
  `{PC : !HasProduct C} `{EC : !HasExponential PC}
  `{PD : !HasProduct D} `{ED : !HasExponential PD}.
Context
  (preservesF : ∀ X Y : C,
    is_product (F X) (F Y) (F (X × Y)) (fmap F π1) (fmap F π2)).
Context
  (preservesG : ∀ X Y : C,
    is_product (G X) (G Y) (G (X × Y)) (fmap G π1) (fmap G π2)).
Context (α : F ⇒ G).

(** Naturality of evaluation and the product comparison law
    establish compatibility without an inverse of any component. *)

(** 求值的自然性及积比较的相容律给出相容性，无需任何分量的逆。 *)

Lemma exp_cmp_boundary (X Y : C)
  : (α Y ^ id[F X]) ∘ exp_cmp F preservesF X Y
    ≈ (id[G Y] ^ α X) ∘ exp_cmp G preservesG X Y ∘ α (Y ^ X).
Proof.
  apply exp_ext.
  change (uncurry ((α Y ^ id[F X]) ∘ exp_cmp F preservesF X Y)
    ≈ uncurry ((id[G Y] ^ α X) ∘ exp_cmp G preservesG X Y ∘ α (Y ^ X))).
  rewrite (comp_assoc (id[G Y] ^ α X)
    (exp_cmp G preservesG X Y) (α (Y ^ X))).
  rewrite !exp_uncurry_dimap, exp_uncurry_comp_r.
  unfold uncurry.
  rewrite (exp_cmp_eval F preservesF X Y),
    (exp_cmp_eval G preservesG X Y), cross_id, comp_id_r, comp_id_l.
  rewrite !comp_assoc, <- cross_comp, comp_id_r, comp_id_l.
  rewrite <- (comp_assoc (α Y) (fmap F eval)
    (preserved_product_inv F preservesF (Y ^ X) X)).
  rewrite (nat_naturality α eval), comp_assoc,
    (preserved_product_inv_boundary F G preservesF preservesG α).
  reflexivity.
Qed.

End ExponentialBoundary.

(** ** Composition without Exponential Preservation

    Fix products and exponentials in three categories. Supply only
    binary-product preservation for two functors and their composite;
    the last witness may be [preserved_product_comp] or another one.
    The comparison equation does not assert that any comparison is
    invertible, and needs no terminal objects. *)

(** ** 不依赖指数保持性的复合

    固定三个范畴中的积和指数，只给两个函子及其复合的二元积保持性；最后
    的见证可以是 [preserved_product_comp]，也可以另给。比较方程不声称
    任一比较可逆，也不需要终对象。 *)

Section ExponentialComposition.
Context {C D E : Cat} (F : Fct C D) (G : Fct D E).
Context
  `{PC : !HasProduct C} `{EC : !HasExponential PC}
  `{PD : !HasProduct D} `{ED : !HasExponential PD}
  `{PE : !HasProduct E} `{EE : !HasExponential PE}.
Context
  (preservesF : ∀ X Y : C,
    is_product (F X) (F Y) (F (X × Y)) (fmap F π1) (fmap F π2)).
Context
  (preservesG : ∀ X Y : D,
    is_product (G X) (G Y) (G (X × Y)) (fmap G π1) (fmap G π2)).
Context
  (preservesGF : ∀ X Y : C,
    is_product ((G ∘F F) X) ((G ∘F F) Y)
      ((G ∘F F) (X × Y))
      (fmap (G ∘F F) π1) (fmap (G ∘F F) π2)).

(** The composite comparison factors through the mapped first comparison
    and the second comparison. All maps retain their original data. *)

(** 复合比较分解为首比较的像与第二个比较；所有映射保留原数据。 *)

Lemma exp_cmp_comp (X Y : C)
  : exp_cmp (G ∘F F) preservesGF X Y
    ≈ exp_cmp G preservesG (F X) (F Y) ∘ fmap G (exp_cmp F preservesF X Y).
Proof.
  apply exp_ext.
  unfold exp_cmp at 1 2.
  rewrite exp_β, exp_uncurry_comp_r, exp_β,
    (preserved_product_inv_comp F G preservesF preservesG preservesGF).
  change (fmap G (fmap F eval) ∘
    (fmap G (preserved_product_inv F preservesF (Y ^ X) X) ∘
      preserved_product_inv G preservesG (F (Y ^ X)) (F X))
    ≈ (fmap G eval ∘
      preserved_product_inv G preservesG (F Y ^ F X) (F X)) ∘
      (fmap G (exp_cmp F preservesF X Y) × id)).
  transitivity (fmap G (fmap F eval ∘
      preserved_product_inv F preservesF (Y ^ X) X) ∘
    preserved_product_inv G preservesG (F (Y ^ X)) (F X)).
  - rewrite fmap_comp, comp_assoc. reflexivity.
  - rewrite <- (exp_cmp_eval F preservesF X Y), fmap_comp,
      !comp_assoc.
    apply comp_proper; [reflexivity |].
    pose proof (preserved_product_inv_natural G preservesG
      (exp_cmp F preservesF X Y) id[F X]) as H.
    rewrite (fmap_id (IsFct := isFct G)) in H. exact H.
Defined.

End ExponentialComposition.

(** ** Comparing Exponentials along a Functor

    Fix source terminal and product structures, products in the target, and
    exponentials in both categories. For a cartesian functor [F], construct
    the exponential comparison and its evaluation and currying equations. *)

(** ** 沿函子比较指数对象

    固定来源的终对象与积、目标的积以及两侧的指数结构，为笛卡尔函子 [F]
    构造指数比较，并给出求值和柯里化方程。 *)

Section CartesianComparison.
Context {C D : Cat} (F : Fct C D)
  `{TC : !HasTerminal C} `{PC : !HasProduct C}
  `{EC : !HasExponential PC}
  `{PD : !HasProduct D} `{ED : !HasExponential PD}
  `{HF : !IsCartF F TC PC}.

(** Transpose the image evaluation after the inverse product comparison. *)

(** 像求值与逆向积比较复合后转置。 *)

Definition fct_exp_cmp (X Y : C)
  : Hom (F (Y ^ X)) (F Y ^ F X)
  := exp_cmp F (fct_product (F := F)) X Y.

(** Currying is preserved through the canonical comparisons. *)

(** 柯里化通过规范比较得到保持。 *)

Lemma fct_curry {X Y Z : C} (f : Hom (Z × X) Y)
  : fct_exp_cmp X Y ∘ fmap F (ƛ f)
    ≈ ƛ (fmap F f ∘ fct_product_inv F Z X).
Proof. apply exp_cmp_curry. Qed.

(** Evaluation is preserved in the same comparison square. *)

(** 求值在同一比较方形中得到保持。 *)

Lemma fct_eval (X Y : C)
  : eval ∘ (fct_exp_cmp X Y × id)
    ≈ fmap F eval ∘ fct_product_inv F (Y ^ X) X.
Proof. apply exp_cmp_eval. Qed.

End CartesianComparison.
