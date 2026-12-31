From Cats Require Import
  STLC.TermPresheaf.Exponential
  STLC.TermPresheaf.Cartesian
  STLC.TermPresheaf.Embedding
  STLC.TermPresheaf.Curry
  STLC.TermPresheaf.Core
  STLC.Types.Category
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Terminal
  Cat.Functor.Cartesian
  Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import
  Core
  Product.

#[local]
Existing Instances TyCat_HasProduct TyCat_HasExponential.

(** * Binary Operations and Substitution *)

(** * 二元运算与代换 *)

Section TermPresheafBinary.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.

(** ** Existing fullness through the product comparison

    Both input presheaves remain actual syntax term presheaves. Compose
    the accepted split/pair comparison with the existing transparent
    fullness preimage. Reconstruction and selected curry compatibility
    reuse the accepted paths, not a new universal-property proof. *)

(** ** 通过积比较使用已有满性

    两个输入预层仍为实际语法项预层。将已接收拆分/配对比较与已有透明满性
    原像复合。重构及选定柯里化相容性复用已接收路径，不重新证明泛性质。 *)

Section TermBinaryRecovery.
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
      @curry T _ _ A U Z (TermBinarySub α).
Proof.
  apply term_syntax_faithful.
  transitivity (TermRepresentableCurryN Z A U α).
  - exact (term_syntax_image_preimage (TermRepresentableCurryN Z A U α)).
  - symmetry. exact (term_binary_curry_image α).
Qed.

End TermBinaryRecovery.

(** ** The existing product action and recovered substitutions

    Change both syntax inputs contravariantly and the result covariantly.
    Product and functor laws give the action; the accepted full representation
    compares it with composition of actual recovered source substitutions.
    No new relation, universal property or semantic transport is introduced. *)

(** ** 已有积作用及恢复代换

    在两个语法输入上反变换元，在结果上协变换元。积及函子律给出此作用；
    已接收满表示将其与实际恢复源代换的复合比较。不引入新关系、泛性质或
    语义运输。 *)

Section TermBinarySubstitution.
#[local]
Instance diagram_products
  : HasProduct N
  := FctCat_HasProduct (C^op) SetCat@{b e _ l}.
#[local]
Existing Instance TermSyntax_PreservesProduct.

(** Retain the actual maps in the ordinary product-category action. *)

(** 在普通积范畴作用中保留实际映射。 *)

Definition TermBinaryChangeN (Z A U Y D V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
  : PointwiseProductF (P Y) (P D) ⇒ P V
  := @comp N _ _ _ r (@comp N _ _ _ α
      (@cross N diagram_products (P Y) (P D) (P Z) (P A) p q)).

(** Respectfulness is derived from composition and the existing product map. *)

(** 保相等性由复合及已有积映射导出。 *)

Global Instance term_binary_change_proper (Z A U Y D V : Ty B)
  : Proper (NatEq ==> NatEq ==> NatEq ==> NatEq ==> NatEq)
      (TermBinaryChangeN Z A U Y D V).
Proof.
  intros α β H p p' K q q' L r r' M.
  unfold TermBinaryChangeN. rewrite H, K, L, M. reflexivity.
Qed.

(** Identity substitution uses only the original category/product laws. *)

(** 恒等代换仅使用原范畴及积律。 *)

Lemma term_binary_change_id (Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
  : TermBinaryChangeN Z A U Z A U α IdN IdN IdN ≈N α.
Proof. intros Γ [z a]. reflexivity. Qed.

(** Successive substitutions compose in the input and result directions. *)

(** 相继代换按输入及结果方向复合。 *)

Lemma term_binary_change_comp (Z A U Y D V X E W : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
    (s : P X ⇒ P Y) (t : P E ⇒ P D) (v : P V ⇒ P W)
  : TermBinaryChangeN Y D V X E W (TermBinaryChangeN Z A U Y D V α p q r) s t v ≈N
      TermBinaryChangeN Z A U X E W α (p ∘Nv s) (q ∘Nv t) (v ∘Nv r).
Proof. intros Γ [x e]. reflexivity. Qed.

(** Imaging actual source composition commutes with binary substitution
    by the existing inverse-product comparison naturality. *)

(** 由已有逆积比较自然性，实际源复合的像与二元代换交换。 *)

Lemma term_binary_image_change (Z A U Y D V : Ty B)
    (σ : @Hom T (ty_prod Z A) U) (p : @Hom T Y Z) (q : @Hom T D A) (r : @Hom T U V)
  : TermBinaryImageN Y D V (r ∘ σ ∘ (p × q)) ≈N
      TermBinaryChangeN Z A U Y D V (TermBinaryImageN Z A U σ)
        (fmap F p) (fmap F q) (fmap F r).
Proof.
  pose proof (fct_product_inv_natural F p q) as K.
  unfold TermBinaryImageN, TermBinaryChangeN.
  change (fmap F (r ∘ σ ∘ (p × q)) ∘ fct_product_inv F Y D ≈
    fmap F r ∘ (fmap F σ ∘ fct_product_inv F Z A) ∘ (fmap F p × fmap F q)).
  rewrite !fmap_comp, !comp_assoc, K. reflexivity.
Qed.

(** Recovery commutes with arbitrary natural input/result substitution,
    retaining the actual preimages of all three maps. *)

(** 恢复与任意自然输入/结果代换交换，保留三个映射的实际原像。 *)

Lemma term_binary_sub_change (Z A U Y D V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
  : TermBinarySub Y D V (TermBinaryChangeN Z A U Y D V α p q r) ≈
      term_syntax_preimage r ∘ TermBinarySub Z A U α ∘
      (@cross T _ Y D Z A (term_syntax_preimage p) (term_syntax_preimage q)).
Proof.
  pose (σ := term_syntax_preimage r ∘ TermBinarySub Z A U α ∘
    (@cross T _ Y D Z A (term_syntax_preimage p) (term_syntax_preimage q))).
  transitivity (TermBinarySub Y D V (TermBinaryImageN Y D V σ)).
  - apply term_binary_sub_proper. symmetry.
    transitivity (TermBinaryChangeN Z A U Y D V (TermBinaryImageN Z A U (TermBinarySub Z A U α))
      (fmap F (term_syntax_preimage p)) (fmap F (term_syntax_preimage q))
      (fmap F (term_syntax_preimage r))).
    + exact (term_binary_image_change Z A U Y D V (TermBinarySub Z A U α)
        (term_syntax_preimage p) (term_syntax_preimage q) (term_syntax_preimage r)).
    + apply term_binary_change_proper.
      * exact (term_binary_image_sub Z A U α).
      * exact (term_syntax_image_preimage p).
      * exact (term_syntax_image_preimage q).
      * exact (term_syntax_image_preimage r).
  - exact (term_binary_sub_image Y D V σ).
Qed.

(** Undoing a supplied invertible change uses its three selected inverses. *)

(** 撤销所给可逆换元使用其三个选定逆。 *)

Lemma term_binary_change_inverse_l (Z A U Y D V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
    (p : P Y ≅N P Z) (q : P D ≅N P A) (r : P U ≅N P V)
  : TermBinaryChangeN Y D V Z A U (TermBinaryChangeN Z A U Y D V α p.1 q.1 r.1)
      (InvN p.1 p.2) (InvN q.1 q.2) (InvN r.1 r.2) ≈N α.
Proof.
  transitivity (TermBinaryChangeN Z A U Z A U α
    (p.1 ∘Nv InvN p.1 p.2) (q.1 ∘Nv InvN q.1 q.2) (InvN r.1 r.2 ∘Nv r.1)).
  - exact (term_binary_change_comp Z A U Y D V Z A U α p.1 q.1 r.1
      (InvN p.1 p.2) (InvN q.1 q.2) (InvN r.1 r.2)).
  - transitivity (TermBinaryChangeN Z A U Z A U α IdN IdN IdN).
    + apply term_binary_change_proper; [reflexivity | | |]; intros Γ;
        [exact (snd (p.2 Γ).2) | exact (snd (q.2 Γ).2) | exact (fst (r.2 Γ).2)].
    + exact (term_binary_change_id Z A U α).
Qed.

(** The other round trip uses the opposite original inverse equations. *)

(** 另一往返路径使用另外三条原逆方程。 *)

Lemma term_binary_change_inverse_r (Z A U Y D V : Ty B)
    (β : PointwiseProductF (P Y) (P D) ⇒ P V)
    (p : P Y ≅N P Z) (q : P D ≅N P A) (r : P U ≅N P V)
  : TermBinaryChangeN Z A U Y D V
      (TermBinaryChangeN Y D V Z A U β (InvN p.1 p.2) (InvN q.1 q.2) (InvN r.1 r.2))
      p.1 q.1 r.1 ≈N β.
Proof.
  transitivity (TermBinaryChangeN Y D V Y D V β
    (InvN p.1 p.2 ∘Nv p.1) (InvN q.1 q.2 ∘Nv q.1) (r.1 ∘Nv InvN r.1 r.2)).
  - exact (term_binary_change_comp Y D V Z A U Y D V β
      (InvN p.1 p.2) (InvN q.1 q.2) (InvN r.1 r.2) p.1 q.1 r.1).
  - transitivity (TermBinaryChangeN Y D V Y D V β IdN IdN IdN).
    + apply term_binary_change_proper; [reflexivity | | |]; intros Γ;
        [exact (fst (p.2 Γ).2) | exact (fst (q.2 Γ).2) | exact (snd (r.2 Γ).2)].
    + exact (term_binary_change_id Y D V β).
Qed.

End TermBinarySubstitution.

End TermPresheafBinary.
