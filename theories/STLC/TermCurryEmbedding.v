From Cats Require Import
  STLC.TermCartesianEmbedding
  STLC.TermEmbedding
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.Set
  Cat.Terminal
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Instance.Set.Core
  Instance.Set.Product.

(** * Representation of the Selected Syntax Transpose *)

(** * 选定语法转置的表示 *)

(** ** Evaluation through the same product comparison

    Enable only the existing syntax exponentials and explicit representation
    preservation. Compare the selected transpose with the old representable
    parameter curry by its existing uniqueness, without a new exponential
    claim for arbitrary presheaf parameters or semantic values. *)

(** ** 通过同一积比较的求值

    仅启用已有语法指数及显式表示保持性。由已有唯一性，将选定转置与原可表
    参数柯里化比较，不对任意预层参数或语义值作新指数断言。 *)

Section TermCurryEmbedding.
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

(** The image evaluation uses the canonical inverse product comparison. *)

(** 像求值使用规范逆积比较。 *)

Definition TermSyntaxEvalN (A U : Ty B)
  : PointwiseProductF (P (ty_arr A U)) (P A) ⇒ P U
  := fmap F (@eval T syntax_products syntax_exponentials A U) ∘Nv
      (TermSyntaxProductIso (ty_arr A U) A).2.1.

(** Its boundary is original application up to product beta. *)

(** 其边界由积 β 给出原应用。 *)

Lemma term_syntax_eval (A U : Ty B) : TermSyntaxEvalN A U ≈N TermApplicationN A U.
Proof.
  intros Γ [f a].
  change (TmEq@{b e _} (tm_app (tm_fst (tm_pair f a)) (tm_snd (tm_pair f a))) (tm_app f a)).
  apply tm_eq_app; [apply tm_eq_product_β1 | apply tm_eq_product_β2].
Qed.

(** Image the original selected syntax transpose, retaining its lambda data. *)

(** 映射原选定语法转置，保留其 λ 数据。 *)

Definition TermSyntaxCurryN (Z A U : Ty B) (σ : @Hom T (ty_prod Z A) U)
  : P Z ⇒ P (ty_arr A U)
  := fmap F (@curry T syntax_products syntax_exponentials A U Z σ).

(** The mapped beta path follows product-comparison naturality and the
    original syntax beta law; no new uniqueness proof is involved. *)

(** 像的 β 路径来自积比较自然性及原语法 β 律，不涉及新的唯一性证明。 *)

Lemma term_syntax_curry_β (Z A U : Ty B) (σ : @Hom T (ty_prod Z A) U)
  : (TermSyntaxEvalN A U ∘Nv PointwiseProductN (TermSyntaxCurryN Z A U σ) IdN) ≈N
      (fmap F σ ∘Nv (TermSyntaxProductIso Z A).2.1).
Proof.
  unfold TermSyntaxEvalN, TermSyntaxCurryN.
  change (fmap F eval ∘ (fct_product_inv F (ty_arr A U) A ∘
      (fmap F (curry σ) × id[P A])) ≈
    fmap F σ ∘ fct_product_inv F Z A).
  pose proof (@fct_product_inv_natural T N F syntax_terminal syntax_products
    diagram_products syntax_cart Z A (ty_arr A U) A (curry σ) id) as K.
  rewrite fmap_id in K.
  transitivity (fmap F eval ∘ (fmap F (@cross T syntax_products Z A (ty_arr A U) A (curry σ) (@id T A)) ∘ fct_product_inv F Z A)).
  - apply comp_proper; [reflexivity | symmetry; exact K].
  - rewrite <- comp_assoc, <- fmap_comp.
    rewrite (this (@exp_curry_unique T syntax_products syntax_exponentials A U Z σ)). reflexivity.
Qed.

(** Existing representable curry uniqueness identifies the two selected
    transposes only by specified natural equality. *)

(** 已有可表柯里化唯一性仅按指定自然相等比较两个选定转置。 *)

Lemma term_syntax_curry (Z A U : Ty B) (σ : @Hom T (ty_prod Z A) U)
  : TermSyntaxCurryN Z A U σ ≈N TermRepresentableCurryN Z A U
      (fmap F σ ∘Nv (TermSyntaxProductIso Z A).2.1).
Proof.
  apply term_representable_curry_unique.
  rewrite <- (term_syntax_eval A U). exact (term_syntax_curry_β Z A U σ).
Qed.

End TermCurryEmbedding.
