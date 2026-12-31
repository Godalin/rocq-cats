From Cats Require Import
  STLC.TermPresheaf.Core
  STLC.TermPresheaf.FunctionMap
  STLC.TermPresheaf.Embedding
  STLC.Types.Category
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Induced
  Cat.Functor.Core
  Cat.Functor.FullyFaithful
  STLC.TermPresheaf.Exponential
  STLC.TermPresheaf.Cartesian
  STLC.TermPresheaf.Curry
  Cat.Terminal
  Cat.Functor.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Functor.Product
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Functor.
From Cats.Set.Category Require Import
  Core
  Product.

#[local]
Existing Instances TyCat_HasProduct TyCat_HasExponential.

(** * Two-Sided Action on Syntax Exponentials *)

(** * 语法指数对象的双边作用 *)

Section TermPresheafDimap.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.
Let F : Fct T N := TermSyntaxF.

(** ** Reusing the indexed-image inverse

    All objects remain the existing syntax types. Recover actual singleton
    substitutions from the accepted function maps, using the same transparent
    fullness witness. Functor laws transfer identity and composition; no
    exponential or inverse universal property is proved anew. *)

(** ** 复用索引像逆

    所有对象仍为已有语法类型。使用同一透明满性见证，从已接收函数映射恢复
    实际单变量代换。函子律运输恒等及复合，不重新证明指数或逆的泛性质。 *)

Section TermFunctionSyntax.
Let H : is_fully_faithful F := term_syntax_fully_faithful.
Let I := FullyFaithfulInverseF F H.

(** Recover the actual singleton substitution, not a new syntax Hom. *)

(** 恢复实际单变量代换，而非新的语法 Hom。 *)

Definition TermFunctionSub (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : @Hom T (ty_arr A U) (ty_arr D V)
  := @fmap _ _ I (ty_arr A U) (ty_arr D V) (TermFunctionMapN A D U V d g).

(** The image recovers the supplied two-sided action in specified equality. *)

(** 像按指定相等恢复所给双边作用。 *)

Lemma term_function_sub_image (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : fmap F (TermFunctionSub A D U V d g) ≈N TermFunctionMapN A D U V d g.
Proof. exact (fully_faithful_image_preimage F H (TermFunctionMapN A D U V d g)). Qed.

(** Application of the recovered syntax keeps both actual supplied maps. *)

(** 恢复语法的应用保留两个实际所给映射。 *)

Lemma term_function_sub_β (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
    {Γ : Ctx B} (f : Tm Γ (ty_arr A U)) (a : Tm Γ D)
  : TmEq@{b e _} (tm_app (fmap F (TermFunctionSub A D U V d g) Γ f) a)
      (g Γ (tm_app f (d Γ a))).
Proof.
  exact (tm_eq_trans
    (tm_eq_app (term_function_sub_image A D U V d g Γ f) (tm_eq_refl a))
    (term_function_map_β A D U V d g f a)).
Qed.

(** Respectfulness is inherited from the inverse functor and existing map. *)

(** 保相等性继承自逆函子及已有映射。 *)

Global Instance term_function_sub_proper (A D U V : Ty B)
  : Proper (NatEq ==> NatEq ==> @HomEq T (ty_arr A U) (ty_arr D V))
      (TermFunctionSub A D U V).
Proof.
  intros d d' K g g' L. unfold TermFunctionSub. apply (@fmap_proper (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _).
  exact (term_function_map_proper A D U V d d' K g g' L).
Qed.

(** The actual substitution respects identity by the old inverse functor law. *)

(** 实际代换通过原逆函子律保持恒等。 *)

Lemma term_function_sub_id (A U : Ty B)
  : TermFunctionSub A A U U IdN IdN ≈ @id T (ty_arr A U).
Proof.
  transitivity (@fmap _ _ I (ty_arr A U) (ty_arr A U) IdN).
  - unfold TermFunctionSub. apply (@fmap_proper (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _). exact (term_function_map_id A U).
  - exact (@fmap_id (InducedCat T F) T I (@fmap _ _ I) (isFct I) (ty_arr A U)).
Qed.

(** Contravariant arguments and covariant results retain their order when
    transferred to actual syntax composition. *)

(** 反变参数与协变结果运输到实际语法复合时保留其顺序。 *)

Lemma term_function_sub_comp (A D E U V W : Ty B)
    (d : P D ⇒ P A) (j : P E ⇒ P D) (g : P U ⇒ P V) (h : P V ⇒ P W)
  : TermFunctionSub A E U W (d ∘Nv j) (h ∘Nv g) ≈
      TermFunctionSub D E V W j h ∘ TermFunctionSub A D U V d g.
Proof.
  transitivity (@fmap _ _ I (ty_arr A U) (ty_arr E W)
    (TermFunctionMapN D E V W j h ∘Nv TermFunctionMapN A D U V d g)).
  - unfold TermFunctionSub. apply (@fmap_proper (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _). exact (term_function_map_comp A D E U V W d j g h).
  - exact (@fmap_comp (InducedCat T F) T I (@fmap _ _ I) (isFct I) _ _ _ _ _).
Qed.

(** Reflect the existing chosen function isomorphism with its original inverse. *)

(** 反射已有选定函数同构及其原逆。 *)

Definition TermFunctionSyntaxIso (A D U V : Ty B)
    (d : P D ≅N P A) (g : P U ≅N P V)
  : ty_arr A U ≅[T] ty_arr D V
  := TermSyntaxIsoOfNat (ty_arr A U) (ty_arr D V) (TermFunctionNatIso A D U V d g).

End TermFunctionSyntax.

(** ** Comparing actual actions, not their records

    Keep the original syntax products and exponentials. Existing product
    comparison naturality and curry compatibility identify the two-sided
    term action with the image of the original exponential action. The
    accepted faithful representation then identifies actual substitutions. *)

(** ** 比较实际作用，而非其记录

    保留原语法积与指数。已有积比较自然性及柯里化相容性将双边项作用与原
    指数作用的像比较。已接收忠实表示随后比较实际代换。 *)

Section TermDimapEmbedding.
#[local]
Instance diagram_products
  : HasProduct N
  := FctCat_HasProduct (C^op) SetCat@{b e _ l}.
#[local]
Existing Instance TermSyntax_PreservesProduct.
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
  pose proof (fct_product_inv_natural F (@id T (ty_arr A U)) d) as K.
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
  : fmap F (@exp_dimap T _ _ A D U V d g) ≈N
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
      @exp_dimap T _ _ A D U V d g.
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
      @exp_dimap T _ _ A D U V di.1 gi.1.
Proof. exact (term_dimap_recovered A D U V di.1 gi.1). Qed.

(** The supplied inverse action is compared separately, not replaced by
    a canonical default or identified as an isomorphism record. *)

(** 分别比较所给逆作用，不以规范默认值替代，也不比较同构记录相等。 *)

Lemma term_dimap_iso_inverse (di : D ≅[T] A) (gi : U ≅[T] V)
  : (TermFunctionSyntaxIso A D U V (TermSyntaxIsoImage D A di)
      (TermSyntaxIsoImage U V gi)).2.1 ≈
      @exp_dimap T _ _ D A V U di.2.1 gi.2.1.
Proof. exact (term_dimap_recovered D A V U di.2.1 gi.2.1). Qed.

End TermDimapEmbedding.

End TermPresheafDimap.
