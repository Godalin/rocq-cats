From Cats Require Import
  STLC.TermCurryEmbedding
  STLC.TermCartesianEmbedding
  STLC.TermIsoReflection
  STLC.TermFunctionSyntax
  STLC.TermFunctionMap
  STLC.TermEmbedding
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Terminal
  Cat.Functor.Core
  Cat.Functor.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Functor
  Instance.Set.Core
  Instance.Set.Product.

(** * The Original Syntax Exponential Action under Representation *)

(** * 表示下的原语法指数作用 *)

(** ** Comparing actual actions, not their records

    Keep the original syntax products and exponentials. Existing product
    comparison naturality and curry compatibility identify the two-sided
    term action with the image of the original exponential action. The
    accepted faithful representation then identifies actual substitutions. *)

(** ** 比较实际作用，而非其记录

    保留原语法积与指数。已有积比较自然性及柯里化相容性将双边项作用与原
    指数作用的像比较。已接收忠实表示随后比较实际代换。 *)

Section TermDimapEmbedding.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.
Let F : Fct T N := TermSyntaxF.
Local Instance syntax_terminal : HasTerminal T := TyCat_HasTerminal B.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance syntax_exponentials : HasExponential syntax_products := TyCat_HasExponential B.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance diagram_products : HasProduct N := FctCat_HasProduct (C^op) SetCat@{b e _ l}.
Local Instance syntax_cart : IsCartF F syntax_terminal syntax_products := TermSyntaxIsCartF.
(** ** Two arbitrary source arrows and their recovered action *)

(** ** 两个任意源箭头及其恢复作用 *)

Section Arrows.
Context (A D U V : Ty B) (d : @Hom T D A) (g : @Hom T U V).

(** The body of the original transpose retains the argument and result
    maps after changing the product boundary. *)

(** 改变积边界后，原转置的体保留参数及结果映射。 *)

Lemma term_dimap_body
  : (fmap F (g ∘ eval ∘ (id × d)) ∘ (TermSyntaxProductIso (ty_arr A U) D).2.1) ≈
      (fmap F g ∘ (TermApplicationN A U ∘Nv PointwiseProductN IdN (fmap F d))).
Proof.
  pose proof (@fct_product_inv_natural T N F syntax_terminal syntax_products
    diagram_products syntax_cart (ty_arr A U) D (ty_arr A U) A id d) as K.
  rewrite fmap_id in K.
  transitivity (fmap F g ∘ (TermSyntaxEvalN A U ∘Nv PointwiseProductN IdN (fmap F d))).
  - change (fmap F (g ∘ eval ∘ (id × d)) ∘ fct_product_inv F (ty_arr A U) D ≈
      fmap F g ∘ ((fmap F eval ∘ fct_product_inv F (ty_arr A U) A) ∘
        (id[P (ty_arr A U)] × fmap F d))).
    rewrite !fmap_comp, !comp_assoc, K. reflexivity.
  - rewrite (term_syntax_eval A U). reflexivity.
Qed.

(** The original exponential action has exactly the accepted function-map
    image, by the existing curry comparison and derived respectfulness. *)

(** 原指数作用由已有柯里化比较及导出保相等性，具有确切的已接收函数映射像。 *)

Lemma term_dimap_image
  : fmap F (@exp_dimap T syntax_products syntax_exponentials A D U V d g) ≈N
      TermFunctionMapN A D U V (fmap F d) (fmap F g).
Proof.
  transitivity (TermRepresentableCurryN (ty_arr A U) D V
    (fmap F (g ∘ eval ∘ (id × d)) ∘Nv (TermSyntaxProductIso (ty_arr A U) D).2.1)).
  - exact (term_syntax_curry (ty_arr A U) D V (g ∘ eval ∘ (id × d))).
  - transitivity (TermRepresentableCurryN (ty_arr A U) D V
      (fmap F g ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN (fmap F d)))).
    + apply term_representable_curry_proper. exact term_dimap_body.
    + symmetry. exact (term_function_map_curry A D U V (fmap F d) (fmap F g)).
Qed.

(** Faithfulness compares the recovered actual substitution with the
    original action, without equality of chosen lambda representations. *)

(** 忠实性比较恢复的实际代换与原作用，不要求选定 λ 表示原生相等。 *)

Lemma term_dimap_recovered
  : TermFunctionSub A D U V (fmap F d) (fmap F g) ≈
      @exp_dimap T syntax_products syntax_exponentials A D U V d g.
Proof.
  apply term_syntax_faithful.
  transitivity (TermFunctionMapN A D U V (fmap F d) (fmap F g)).
  - exact (term_function_sub_image A D U V (fmap F d) (fmap F g)).
  - symmetry. exact term_dimap_image.
Qed.

End Arrows.
Context (A D U V : Ty B).

(** For supplied syntax isomorphisms, retain their image choices before
    comparing the recovered forward action. *)

(** 对所给语法同构，在比较恢复的正向作用前保留其像选择。 *)

Lemma term_dimap_iso_forward (di : D ≅[T] A) (gi : U ≅[T] V)
  : (TermFunctionSyntaxIso A D U V (TermSyntaxIsoImage D A di)
      (TermSyntaxIsoImage U V gi)).1 ≈
      @exp_dimap T syntax_products syntax_exponentials A D U V di.1 gi.1.
Proof. exact (term_dimap_recovered A D U V di.1 gi.1). Qed.

(** The supplied inverse action is compared separately, not replaced by
    a canonical default or identified as an isomorphism record. *)

(** 分别比较所给逆作用，不以规范默认值替代，也不比较同构记录相等。 *)

Lemma term_dimap_iso_inverse (di : D ≅[T] A) (gi : U ≅[T] V)
  : (TermFunctionSyntaxIso A D U V (TermSyntaxIsoImage D A di)
      (TermSyntaxIsoImage U V gi)).2.1 ≈
      @exp_dimap T syntax_products syntax_exponentials D A V U di.2.1 gi.2.1.
Proof. exact (term_dimap_recovered D A V U di.2.1 gi.2.1). Qed.

End TermDimapEmbedding.
