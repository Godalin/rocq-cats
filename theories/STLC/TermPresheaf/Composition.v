From Cats Require Import
  STLC.TermPresheaf.Exponential
  STLC.TermPresheaf.Cartesian
  STLC.TermPresheaf.Binary
  STLC.TermPresheaf.Embedding
  STLC.TermPresheaf.Curry
  STLC.TermPresheaf.Core
  STLC.Types.Category
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.FiniteProducts
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.InternalHom
  Cat.Exponential.ContextCategory.
From Cats.Set.Category Require Import
  Core
  Product.

#[local]
Existing Instances TyCat_HasProduct TyCat_HasExponential.

(** * Internal Composition and Its Category *)

(** * 内部复合及其范畴 *)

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
#[local]
Instance diagram_products
  : HasProduct N
  := FctCat_HasProduct (C^op) SetCat@{b e _ l}.

(** Image the original internal composition using the original pair comparison. *)

(** 使用原配对比较，映射原内部复合。 *)

Definition TermInternalCompN (A U V : Ty B)
  : PointwiseProductF (P (ty_arr U V)) (P (ty_arr A U)) ⇒ P (ty_arr A V)
  := TermBinaryImageN (ty_arr U V) (ty_arr A U) (ty_arr A V)
      (@internal_comp T _ _ A U V).

(** Compose two natural function maps with the same syntax parameter. *)

(** 复合具有同一语法参数的两个自然函数映射。 *)

Definition TermComposeN (Z A U V : Ty B)
    (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U)) : P Z ⇒ P (ty_arr A V)
  := TermInternalCompN A U V ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} g f.

(** Keep the original selected identity in every syntax parameter. *)

(** 在每个语法参数中保留原选定恒等。 *)

Definition TermIdentityN (Z A : Ty B) : P Z ⇒ P (ty_arr A A)
  := fmap F (@exp_id T _ (TyCat_HasExponential B) A Z).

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
  apply (func_proper (TermInternalCompN A U V Γ) (g Γ z,f Γ z) (g' Γ z,f' Γ z)).
  split; [exact (H Γ z) | exact (K Γ z)].
Qed.

(** Original source application maps to actual term application. *)

(** 原源应用映射到实际项应用。 *)

Lemma term_apply_image (Z A U : Ty B)
    (f : @Hom T Z (ty_arr A U)) (a : @Hom T Z A)
  : fmap F (@app T _ _ A U Z f a) ≈N
      TermApplyN Z A U (fmap F f) (fmap F a).
Proof.
  pose proof (@preserved_pair T N F _ diagram_products
    term_syntax_product (ty_arr A U) A Z f a) as K.
  unfold app. rewrite fmap_comp.
  transitivity (TermSyntaxEvalN A U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} (fmap F f) (fmap F a)).
  - intros Γ z.
    exact (func_proper (fmap F eval Γ) _ _ (K Γ z)).
  - unfold TermApplyN. rewrite (term_syntax_eval A U). reflexivity.
Qed.

(** Original source composition has the represented binary composition image. *)

(** 原源复合以表示后的二元复合为像。 *)

Lemma term_compose_image (Z A U V : Ty B)
    (g : @Hom T Z (ty_arr U V)) (f : @Hom T Z (ty_arr A U))
  : fmap F (@exp_comp T _ _ Z A U V g f) ≈N
      TermComposeN Z A U V (fmap F g) (fmap F f).
Proof.
  pose proof (@preserved_pair T N F _ diagram_products
    term_syntax_product (ty_arr U V) (ty_arr A U) Z g f) as K.
  unfold exp_comp. rewrite fmap_comp. intros Γ z.
  exact (func_proper (fmap F (internal_comp A U V) Γ) _ _ (K Γ z)).
Qed.

(** Fullness supplies source representatives of arbitrary natural function maps. *)

(** 满性为任意自然函数映射给出源代表。 *)

Lemma term_compose_recover (Z A U V : Ty B)
    (g : P Z ⇒ P (ty_arr U V)) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A U V g f ≈N
      fmap F (@exp_comp T _ _ Z A U V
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
  rewrite <- (term_apply_image Z A V
    (@exp_comp T _ (TyCat_HasExponential B) Z A U V g0 f0) a0),
    <- (term_apply_image Z U V g0
      (@app T _ (TyCat_HasExponential B) A U Z f0 a0)).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_app T _ _ Z A U V g0 f0 a0)).
Qed.

(** The represented original identity is a left unit. *)

(** 表示后的原恒等为左单位。 *)

Lemma term_compose_id_l (Z A U : Ty B) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A U U (TermIdentityN Z U) f ≈N f.
Proof.
  pose (f0 := (term_syntax_preimage f : @Hom T Z (ty_arr A U))).
  assert (Hf : fmap F f0 ≈N f) by exact (term_syntax_image_preimage f).
  rewrite <- Hf. unfold TermIdentityN.
  rewrite <- (term_compose_image Z A U U
    (@exp_id T _ (TyCat_HasExponential B) U Z) f0).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_id_l T _ _ Z A U f0)).
Qed.

(** The opposite unit path retains that same selected identity. *)

(** 另一单位路径保留同一选定恒等。 *)

Lemma term_compose_id_r (Z A U : Ty B) (f : P Z ⇒ P (ty_arr A U))
  : TermComposeN Z A A U f (TermIdentityN Z A) ≈N f.
Proof.
  pose (f0 := (term_syntax_preimage f : @Hom T Z (ty_arr A U))).
  assert (Hf : fmap F f0 ≈N f) by exact (term_syntax_image_preimage f).
  rewrite <- Hf. unfold TermIdentityN.
  rewrite <- (term_compose_image Z A A U f0
    (@exp_id T _ (TyCat_HasExponential B) A Z)).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_id_r T _ _ Z A U f0)).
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
  rewrite <- (term_compose_image Z A U W
    (@exp_comp T _ (TyCat_HasExponential B) Z U V W h0 g0) f0),
    <- (term_compose_image Z A V W h0
      (@exp_comp T _ (TyCat_HasExponential B) Z A U V g0 f0)).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _ (@exp_comp_assoc T _ _ Z A U V W h0 g0 f0)).
Qed.

(** The selected represented identity evaluates to its actual argument. *)

(** 选定表示恒等在求值后给出实际参数。 *)

Lemma term_identity_apply (Z A : Ty B) (a : P Z ⇒ P A)
  : TermApplyN Z A A (TermIdentityN Z A) a ≈N a.
Proof.
  pose (a0 := (term_syntax_preimage a : @Hom T Z A)).
  assert (Ha : fmap F a0 ≈N a) by exact (term_syntax_image_preimage a).
  rewrite <- Ha. unfold TermIdentityN.
  rewrite <- (term_apply_image Z A A
    (@exp_id T _ (TyCat_HasExponential B) A Z) a0).
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _
    (@exp_id_app T _ _ Z A a0)).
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
  change (fmap F (@exp_id T _ (TyCat_HasExponential B) A Z) ∘ fmap F p0 ≈
    fmap F (@exp_id T _ (TyCat_HasExponential B) A Y)).
  rewrite <- fmap_comp.
  exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ _ _
    (@exp_id_comp T _ _ Z Y A p0)).
Qed.

End TermInternalComposition.

(** ** The category of function maps at a fixed parameter

    Objects remain syntax types and Hom setoids are the original natural
    maps into function-term presheaves. Keep their specified equality and
    selected operations; do not replace the formal Gluing or TyCat Hom.
    The generic fixed-context prerequisite supplies the source category. *)

(** ** 固定参数下函数映射构成的范畴

    对象仍为语法类型，Hom 广集为到函数项预层的原自然映射。保留其指定相等
    及选定运算，不替换正式 Gluing 或 TyCat 的 Hom。通用固定上下文前置给出
    源范畴。 *)

Section TermFunctionCategory.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Let S (Z : Ty B) := @ExpContextCat T _ _ Z.

(** Explicitly assemble the original natural Hom, identity and composition. *)

(** 显式组装原自然 Hom、恒等与复合。 *)

Program Definition TermFunctionCat (Z : Ty B) : Cat@{b l l l l}
  := MakeCat (Ty B)
    {|CatHomSet A U := @HomSet N (P Z) (P (ty_arr A U))
    ; cat_id A := TermIdentityN Z A
    ; cat_comp A U V := TermComposeN Z A U V
    ; cat_comp_proper A U V := term_compose_proper Z A U V
    ; cat_comp_id_r A U := term_compose_id_r Z A U
    ; cat_comp_id_l A U := term_compose_id_l Z A U
    ; cat_comp_assoc A U V W := term_compose_assoc Z A U V W
    |}.

(** The original representation acts on fixed-context source arrows. *)

(** 原表示作用在固定上下文源箭头上。 *)

Program Definition TermContextSyntaxF (Z : Ty B) : Fct (S Z) (TermFunctionCat Z)
  := MakeFct
    {|fobj A := A
    ; fmap A U σ := @fmap T N F Z (ty_arr A U) σ
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros f g H. exact (@fmap_proper T N F (@fmap _ _ F) (isFct F) _ _ f g H).
Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. exact (term_compose_image Z _ _ _ _ _). Qed.

(** Fullness retains the original transparent singleton-term preimage. *)

(** 满性保留原透明单变量项原像。 *)

Definition term_context_syntax_full (Z : Ty B) : is_full (TermContextSyntaxF Z).
Proof.
  intros A U α. exists (term_syntax_preimage α).
  exact (term_syntax_image_preimage α).
Defined.

(** Faithfulness observes the same original substitution equality. *)

(** 忠实性观察同一原代换相等。 *)

Lemma term_context_syntax_faithful (Z : Ty B) : is_faithful (TermContextSyntaxF Z).
Proof.
  intros A U σ τ H. exact (@term_syntax_faithful B Z (ty_arr A U) σ τ H).
Qed.

(** Keep the chosen preimage computational through the complete package. *)

(** 使选定原像经过完整包仍可计算。 *)

Definition term_context_syntax_fully_faithful (Z : Ty B)
  : is_fully_faithful (TermContextSyntaxF Z)
  := (term_context_syntax_full Z, term_context_syntax_faithful Z).

(** Precompose a natural parameter map without changing syntax objects. *)

(** 预合成自然参数映射，不改变语法对象。 *)

Program Definition TermFunctionReindexF {Y Z : Ty B} (p : P Y ⇒ P Z)
  : Fct (TermFunctionCat Z) (TermFunctionCat Y)
  := MakeFct
    {|fobj A := A
    ; fmap A U α :=
      @CompN (C^op) SetCat@{b e _ l} (P Y) (P Z) (P (ty_arr A U)) α p
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g H. apply nat_comp_proper; [exact H | reflexivity]. Qed.
Next Obligation. exact (term_identity_parameter Y Z _ p). Qed.
Next Obligation. exact (term_compose_parameter Y Z _ _ _ _ _ p). Qed.

(** Natural reindexing compares with source reindexing along its actual
    recovered parameter. Components retain the original represented identity. *)

(** 自然重索引与沿实际恢复参数的源重索引比较。分量保留原表示恒等。 *)

Program Definition TermContextReindexIso {Y Z : Ty B} (p : P Y ⇒ P Z)
  : (TermFunctionReindexF p ∘F TermContextSyntaxF Z) ≅N
      (TermContextSyntaxF Y ∘F
        @ExpContextF T _ _ Y Z (term_syntax_preimage p))
  := (MakeNat
    {|nt A := @Cats.Cat.Core.id (TermFunctionCat Y) A|}
    {|nat_naturality := _|}; _).
Next Obligation.
  rewrite term_compose_id_l, term_compose_id_r.
  transitivity (fmap F f ∘Nv fmap F (term_syntax_preimage p)).
  - apply nat_comp_proper; [reflexivity | symmetry; exact (term_syntax_image_preimage p)].
  - symmetry. exact (@fmap_comp T N F (@fmap _ _ F) (isFct F) _ _ _ _ _).
Qed.
Next Obligation.
  intros A. exists (@Cats.Cat.Core.id (TermFunctionCat Y) A). split; apply term_compose_id_l.
Defined.

End TermFunctionCategory.
