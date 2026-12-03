From Cats Require Import
  STLC.TermBinaryRecovery
  STLC.TermCartesianEmbedding
  STLC.TermCartesianPresheaf
  STLC.TermEmbedding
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
  Instance.Set.Core
  Instance.Set.Product.

(** * Substitution of Binary Natural Syntax Operations *)

(** * 二元自然语法运算的代换 *)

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
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance syntax_terminal : HasTerminal T := TyCat_HasTerminal B.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance diagram_products : HasProduct N := FctCat_HasProduct (C^op) SetCat@{b e _ l}.
Local Instance syntax_cart : IsCartF F syntax_terminal syntax_products := TermSyntaxIsCartF.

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
  pose proof (@fct_product_inv_natural T N F syntax_terminal syntax_products
    diagram_products syntax_cart Y D Z A p q) as K.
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
      (@cross T syntax_products Y D Z A (term_syntax_preimage p) (term_syntax_preimage q)).
Proof.
  pose (σ := term_syntax_preimage r ∘ TermBinarySub Z A U α ∘
    (@cross T syntax_products Y D Z A (term_syntax_preimage p) (term_syntax_preimage q))).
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
