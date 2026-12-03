From Cats Require Import
  STLC.TermCurryEmbedding
  STLC.TermCartesianEmbedding
  STLC.TermBinaryRecovery
  STLC.TermEmbedding
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.ProductPreservation
  Cat.Functor.FiniteProducts
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.InternalHom
  Instance.Set.Core
  Instance.Set.Product.

(** * Original Internal Composition on Natural Syntax Maps *)

(** * 自然语法映射上的原内部复合 *)

(** ** Representing the existing internal Hom operations

    Keep the original syntax products/exponentials and the same term
    representation. Product preservation compares application and composition;
    fullness then transfers the original unit and associativity laws to
    natural function maps with a common syntax term-presheaf parameter. *)

(** ** 表示已有内部 Hom 运算

    保留原语法积/指数及同一项表示。积保持性比较应用及复合；满性随后将原
    单位及结合律运输到具有共同语法项预层参数的自然函数映射。 *)

Section TermInternalComposition.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance syntax_exponentials : HasExponential syntax_products := TyCat_HasExponential B.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance diagram_products : HasProduct N := FctCat_HasProduct (C^op) SetCat@{b e _ l}.

(** Image the original internal composition using the original pair comparison. *)

(** 使用原配对比较，映射原内部复合。 *)

Definition TermInternalCompN (A U V : Ty B)
  : PointwiseProductF (P (ty_arr U V)) (P (ty_arr A U)) ⇒ P (ty_arr A V)
  := TermBinaryImageN (ty_arr U V) (ty_arr A U) (ty_arr A V)
      (@internal_comp T syntax_products syntax_exponentials A U V).

(** Compose two natural function maps with the same syntax parameter. *)

(** 复合具有同一语法参数的两个自然函数映射。 *)

Definition TermComposeN (Z A U V : Ty B)
    (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U)) : P Z ⇒ P (ty_arr A V)
  := TermInternalCompN A U V ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} g f.

(** Keep the original selected identity in every syntax parameter. *)

(** 在每个语法参数中保留原选定恒等。 *)

Definition TermIdentityN (Z A : Ty B) : P Z ⇒ P (ty_arr A A)
  := fmap F (@exp_id T syntax_products syntax_exponentials A Z).

(** Application at two natural maps keeps their common parameter. *)

(** 两个自然映射处的应用保留其共同参数。 *)

Definition TermApplyN (Z A U : Ty B) (f : P Z ⇒ P (ty_arr A U)) (a : P Z ⇒ P A)
  : P Z ⇒ P U
  := TermApplicationN A U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} f a.

(** Composition respects both maps by their already respectful components. *)

(** 复合由已有保相等分量保持两个映射的相等。 *)

Global Instance term_compose_proper (Z A U V : Ty B)
  : Proper (NatEq ==> NatEq ==> NatEq) (TermComposeN Z A U V).
Proof.
  intros g g' H f f' K Γ z.
  apply (@func_proper _ _ (TermInternalCompN A U V Γ) (g Γ z,f Γ z) (g' Γ z,f' Γ z)).
  split; [exact (H Γ z) | exact (K Γ z)].
Qed.

(** Original source application maps to actual term application. *)

(** 原源应用映射到实际项应用。 *)

Lemma term_apply_image (Z A U : Ty B)
    (f : @Hom T Z (ty_arr A U)) (a : @Hom T Z A)
  : fmap F (@app T syntax_products syntax_exponentials A U Z f a) ≈N
      TermApplyN Z A U (fmap F f) (fmap F a).
Proof.
  pose proof (@preserved_pair T N F syntax_products diagram_products
    term_syntax_product (ty_arr A U) A Z f a) as K.
  unfold app. rewrite fmap_comp.
  transitivity (TermSyntaxEvalN A U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} (fmap F f) (fmap F a)).
  - intros Γ z.
    exact (@func_proper _ _ (fmap F eval Γ) _ _ (K Γ z)).
  - unfold TermApplyN. rewrite (term_syntax_eval A U). reflexivity.
Qed.

(** Original source composition has the represented binary composition image. *)

(** 原源复合以表示后的二元复合为像。 *)

Lemma term_compose_image (Z A U V : Ty B)
    (g : @Hom T Z (ty_arr U V)) (f : @Hom T Z (ty_arr A U))
  : fmap F (@exp_comp T syntax_products syntax_exponentials Z A U V g f) ≈N
      TermComposeN Z A U V (fmap F g) (fmap F f).
Proof.
  pose proof (@preserved_pair T N F syntax_products diagram_products
    term_syntax_product (ty_arr U V) (ty_arr A U) Z g f) as K.
  unfold exp_comp. rewrite fmap_comp. intros Γ z.
  exact (@func_proper _ _ (fmap F (internal_comp A U V) Γ) _ _ (K Γ z)).
Qed.

(** Fullness supplies source representatives of arbitrary natural function maps. *)

(** 满性为任意自然函数映射给出源代表。 *)

Lemma term_compose_recover (Z A U V : Ty B)
    (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A U V g f ≈N
      fmap F (@exp_comp T syntax_products syntax_exponentials Z A U V
        (term_syntax_preimage g) (term_syntax_preimage f)).
Proof.
  transitivity (TermComposeN Z A U V (fmap F (term_syntax_preimage g)) (fmap F (term_syntax_preimage f))).
  - apply term_compose_proper; symmetry; apply term_syntax_image_preimage.
  - symmetry. exact (term_compose_image Z A U V (term_syntax_preimage g) (term_syntax_preimage f)).
Qed.

(** Application respects both natural maps without additional evidence. *)

(** 应用保持两个自然映射的相等，不需要额外证据。 *)

Global Instance term_apply_proper (Z A U : Ty B)
  : Proper (NatEq ==> NatEq ==> NatEq) (TermApplyN Z A U).
Proof. intros f g H a b K Γ z. exact (tm_eq_app (H Γ z) (K Γ z)). Qed.

(** Represented internal composition evaluates by successive original applications. *)

(** 表示后的内部复合按相继原应用求值。 *)

Lemma term_compose_apply (Z A U V : Ty B)
    (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U)) (a : P Z ⇒ P A)
  : TermApplyN Z A V (TermComposeN Z A U V g f) a ≈N
      TermApplyN Z U V g (TermApplyN Z A U f a).
Proof.
  pose (g0 := (term_syntax_preimage g : @Hom T Z (ty_arr U V))).
  pose (f0 := (term_syntax_preimage f : @Hom T Z (ty_arr A U))).
  pose (a0 := (term_syntax_preimage a : @Hom T Z A)).
  assert (Hg : fmap F g0 ≈N g) by exact (term_syntax_image_preimage g).
  assert (Hf : fmap F f0 ≈N f) by exact (term_syntax_image_preimage f).
  assert (Ha : fmap F a0 ≈N a) by exact (term_syntax_image_preimage a).
  rewrite <- Hg, <- Hf, <- Ha.
  rewrite <- (term_compose_image Z A U V g0 f0), <- (term_apply_image Z A U f0 a0).
  rewrite <- (term_apply_image Z A V (@exp_comp T syntax_products syntax_exponentials Z A U V g0 f0) a0),
    <- (term_apply_image Z U V g0 (@app T syntax_products syntax_exponentials A U Z f0 a0)).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_app T syntax_products syntax_exponentials Z A U V g0 f0 a0)).
Qed.

(** The represented original identity is a left unit. *)

(** 表示后的原恒等为左单位。 *)

Lemma term_compose_id_l (Z A U : Ty B) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A U U (TermIdentityN Z U) f ≈N f.
Proof.
  pose (f0 := (term_syntax_preimage f : @Hom T Z (ty_arr A U))).
  assert (Hf : fmap F f0 ≈N f) by exact (term_syntax_image_preimage f).
  rewrite <- Hf. unfold TermIdentityN.
  rewrite <- (term_compose_image Z A U U (@exp_id T syntax_products syntax_exponentials U Z) f0).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_id_l T syntax_products syntax_exponentials Z A U f0)).
Qed.

(** The opposite unit path retains that same selected identity. *)

(** 另一单位路径保留同一选定恒等。 *)

Lemma term_compose_id_r (Z A U : Ty B) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A A U f (TermIdentityN Z A) ≈N f.
Proof.
  pose (f0 := (term_syntax_preimage f : @Hom T Z (ty_arr A U))).
  assert (Hf : fmap F f0 ≈N f) by exact (term_syntax_image_preimage f).
  rewrite <- Hf. unfold TermIdentityN.
  rewrite <- (term_compose_image Z A A U f0 (@exp_id T syntax_products syntax_exponentials A Z)).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_id_r T syntax_products syntax_exponentials Z A U f0)).
Qed.

(** Associativity is the image of original contextual associativity, not
    equality of the selected lambda trees. *)

(** 结合律为原上下文结合律的像，而非选定 λ 树的原生相等。 *)

Lemma term_compose_assoc (Z A U V W : Ty B)
    (h : P Z ⇒ P (ty_arr V W)) (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A U W (TermComposeN Z U V W h g) f ≈N
      TermComposeN Z A V W h (TermComposeN Z A U V g f).
Proof.
  pose (h0 := (term_syntax_preimage h : @Hom T Z (ty_arr V W))).
  pose (g0 := (term_syntax_preimage g : @Hom T Z (ty_arr U V))).
  pose (f0 := (term_syntax_preimage f : @Hom T Z (ty_arr A U))).
  assert (Hh : fmap F h0 ≈N h) by exact (term_syntax_image_preimage h).
  assert (Hg : fmap F g0 ≈N g) by exact (term_syntax_image_preimage g).
  assert (Hf : fmap F f0 ≈N f) by exact (term_syntax_image_preimage f).
  rewrite <- Hh, <- Hg, <- Hf.
  rewrite <- (term_compose_image Z U V W h0 g0), <- (term_compose_image Z A U V g0 f0).
  rewrite <- (term_compose_image Z A U W (@exp_comp T syntax_products syntax_exponentials Z U V W h0 g0) f0),
    <- (term_compose_image Z A V W h0 (@exp_comp T syntax_products syntax_exponentials Z A U V g0 f0)).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_assoc T syntax_products syntax_exponentials Z A U V W h0 g0 f0)).
Qed.

(** The selected represented identity evaluates to its actual argument. *)

(** 选定表示恒等在求值后给出实际参数。 *)

Lemma term_identity_apply (Z A : Ty B) (a : P Z ⇒ P A)
  : TermApplyN Z A A (TermIdentityN Z A) a ≈N a.
Proof.
  pose (a0 := (term_syntax_preimage a : @Hom T Z A)).
  assert (Ha : fmap F a0 ≈N a) by exact (term_syntax_image_preimage a).
  rewrite <- Ha. unfold TermIdentityN.
  rewrite <- (term_apply_image Z A A (@exp_id T syntax_products syntax_exponentials A Z) a0).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _
    (@exp_id_app T syntax_products syntax_exponentials Z A a0)).
Qed.

(** Composition commutes with any natural syntax parameter change. *)

(** 复合与任意自然语法参数变换交换。 *)

Lemma term_compose_parameter (Y Z A U V : Ty B)
    (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U)) (p : P Y ⇒ P Z)
  : (TermComposeN Z A U V g f ∘Nv p) ≈N
      TermComposeN Y A U V (g ∘Nv p) (f ∘Nv p).
Proof. intros Γ y. reflexivity. Qed.

(** Identity is invariant under the same parameter changes by the original
    source identity substitution law. *)

(** 恒等通过原源恒等代换律在同一参数变换下不变。 *)

Lemma term_identity_parameter (Y Z A : Ty B) (p : P Y ⇒ P Z)
  : (TermIdentityN Z A ∘Nv p) ≈N TermIdentityN Y A.
Proof.
  pose (p0 := (term_syntax_preimage p : @Hom T Y Z)).
  assert (Hp : fmap F p0 ≈N p) by exact (term_syntax_image_preimage p).
  rewrite <- Hp. unfold TermIdentityN.
  change (fmap F (@exp_id T syntax_products syntax_exponentials A Z) ∘ fmap F p0 ≈
    fmap F (@exp_id T syntax_products syntax_exponentials A Y)).
  rewrite <- fmap_comp.
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _
    (@exp_id_comp T syntax_products syntax_exponentials Z Y A p0)).
Qed.

End TermInternalComposition.
