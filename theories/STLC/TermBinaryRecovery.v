From Cats Require Import
  STLC.TermCurryEmbedding
  STLC.TermCartesianEmbedding
  STLC.TermCartesianPresheaf
  STLC.TermEmbedding
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core.
From Cats.Set.Category Require Import
  Core
  Product.

(** * Recovering Binary Natural Operations as Actual Syntax *)

(** * 将二元自然运算恢复为实际语法 *)

(** ** Existing fullness through the product comparison

    Both input presheaves remain actual syntax term presheaves. Compose
    the accepted split/pair comparison with the existing transparent
    fullness preimage. Reconstruction and selected curry compatibility
    reuse the accepted paths, not a new universal-property proof. *)

(** ** 通过积比较使用已有满性

    两个输入预层仍为实际语法项预层。将已接收拆分/配对比较与已有透明满性
    原像复合。重构及选定柯里化相容性复用已接收路径，不重新证明泛性质。 *)

Section TermBinaryRecovery.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance syntax_exponentials : HasExponential syntax_products := TyCat_HasExponential B.
Context (Z A U : Ty B).
Let Q := PointwiseProductF (P Z) (P A).

(** Image an actual product-domain substitution on an actual pair of terms. *)

(** 将实际积定义域代换映射到实际项对上。 *)

Definition TermBinaryImageN (σ : @Hom T (ty_prod Z A) U) : Q ⇒ P U
  := fmap F σ ∘Nv TermProductPairN Z A.

(** Recover the original singleton assignment by the accepted preimage. *)

(** 通过已接收原像恢复原单变量赋值。 *)

Definition TermBinarySub (α : Q ⇒ P U) : @Hom T (ty_prod Z A) U
  := term_syntax_preimage (α ∘Nv TermProductSplitN Z A).

(** Respectfulness follows from the existing preimage and composition. *)

(** 保相等性来自已有原像及复合。 *)

Global Instance term_binary_sub_proper
  : Proper (NatEq ==> @HomEq T (ty_prod Z A) U) TermBinarySub.
Proof.
  intros α β H. unfold TermBinarySub.
  refine (@term_syntax_preimage_proper B (ty_prod Z A) U
    (α ∘Nv TermProductSplitN Z A) (β ∘Nv TermProductSplitN Z A) _).
  apply nat_comp_proper; [exact H | reflexivity].
Qed.

(** Image after recovery observes the original binary natural operation. *)

(** 恢复后映射观察原二元自然运算。 *)

Lemma term_binary_image_sub (α : Q ⇒ P U)
  : TermBinaryImageN (TermBinarySub α) ≈N α.
Proof.
  assert (K : fmap F (TermBinarySub α) ≈N (α ∘Nv TermProductSplitN Z A))
    by exact (term_syntax_image_preimage (α ∘Nv TermProductSplitN Z A)).
  unfold TermBinaryImageN.
  rewrite K. intros Γ [z a].
  exact (func_proper (α Γ) _ _ (term_product_pair_split Z A Γ (z,a))).
Qed.

(** Recovery after imaging returns the original substitution by specified
    source equality, not native product eta. *)

(** 映射后恢复按指定源相等返回原代换，而非原生积 η。 *)

Lemma term_binary_sub_image (σ : @Hom T (ty_prod Z A) U)
  : TermBinarySub (TermBinaryImageN σ) ≈ σ.
Proof.
  unfold TermBinarySub.
  transitivity (term_syntax_preimage (fmap F σ)).
  - refine (@term_syntax_preimage_proper B (ty_prod Z A) U _ _ _).
    unfold TermBinaryImageN. intros Γ t.
    exact (func_proper (fmap F σ Γ) _ _ (term_product_split_pair Z A Γ t)).
  - exact (term_syntax_preimage_image σ).
Qed.

(** The selected syntax transpose of any recovered binary operation has
    the existing representable curry as its image. *)

(** 任意恢复二元运算的选定语法转置以已有可表柯里化为像。 *)

Lemma term_binary_curry_image (α : Q ⇒ P U)
  : TermSyntaxCurryN Z A U (TermBinarySub α) ≈N TermRepresentableCurryN Z A U α.
Proof.
  transitivity (TermRepresentableCurryN Z A U (TermBinaryImageN (TermBinarySub α))).
  - exact (term_syntax_curry Z A U (TermBinarySub α)).
  - apply term_representable_curry_proper. exact (term_binary_image_sub α).
Qed.

(** Recovering the existing curry agrees with currying the recovered
    binary substitution, by the same accepted faithfulness. *)

(** 由同一已接收忠实性，恢复已有柯里化与柯里化恢复的二元代换相等。 *)

Lemma term_binary_curry_sub (α : Q ⇒ P U)
  : term_syntax_preimage (TermRepresentableCurryN Z A U α) ≈
      @curry T syntax_products syntax_exponentials A U Z (TermBinarySub α).
Proof.
  apply term_syntax_faithful.
  transitivity (TermRepresentableCurryN Z A U α).
  - exact (term_syntax_image_preimage (TermRepresentableCurryN Z A U α)).
  - symmetry. exact (term_binary_curry_image α).
Qed.

End TermBinaryRecovery.
