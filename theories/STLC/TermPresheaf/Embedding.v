From Cats Require Import
  STLC.TermPresheaf.Core
  STLC.Types.Category
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Induced
  Cat.Functor.Core
  Cat.Functor.Transport
  Cat.Functor.FullyFaithful
  Cat.Presheaf.Core
  Cat.Yoneda.
From Cats.Set.Category Require Import
  Core
  Hom.

(** * The Term Embedding and Reflection of Isomorphisms *)

(** * 项嵌入与同构的反射 *)

Section TermPresheafEmbedding.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.

(** ** Yoneda with the supplied singleton representatives

    Keep the existing type category and its singleton substitution arrows.
    Transport the existing Yoneda embedding along the accepted singleton
    term comparisons; no new functor laws or universal property are
    reproved. Fullness below retains an actual term-valued substitution. *)

(** ** 使用给定单变量代表的 Yoneda

    保留已有类型范畴及其单变量代换态射。沿已接收单变量项比较运输已有 Yoneda
    嵌入，不重证函子律或泛性质。下方的满性保留实际项值代换。 *)

Section TermEmbedding.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.
Let YF : Fct T N := @Embedding C ∘F
  (@InducedInclusionF C (Ty B) (λ A, ∅ ▻ A)).

(** Reverse the accepted singleton comparison as the object representative
    required by the general functor transport. Both maps stay unchanged. *)

(** 将已接收单变量比较反向作为通用函子运输所需的对象代表，两个映射均不变。 *)

Definition term_syntax_representative (A : Ty B) : P A ≅[N] (@ℎ2F C (∅ ▻ A)).
Proof.
  exists (TermSingletonN A), (SingletonTermN A). split; intros Γ.
  - exact (snd ((singleton_term_nat_iso A).2 Γ).2).
  - exact (fst ((singleton_term_nat_iso A).2 Γ).2).
Defined.

(** The syntax representation reuses the existing representative transport. *)

(** 语法表示复用已有代表运输。 *)

Definition TermSyntaxF : Fct T N := TransportF YF P term_syntax_representative.

(** The general transport supplies the natural comparison to the original
    restricted Yoneda embedding, retaining the singleton maps as components. *)

(** 通用运输给出到原受限 Yoneda 嵌入的自然比较，分量保留单变量映射。 *)

Definition TermSyntaxYonedaIso : TermSyntaxF ≅N YF
  := TransportIso YF P term_syntax_representative.

(** A natural term map is read at the singleton identity variable by the
    existing native Yoneda evaluation; no quotient or resizing is used. *)

(** 通过已有原生 Yoneda 求值，在单变量恒等变量处读取自然项映射，不使用商或重缩宇宙。 *)

Definition term_syntax_preimage {A U : Ty B} (α : P A ⇒ P U) : @Hom T A U
  := sub_empty ▻Sub yoneda_func
      (α ∘Nv (SingletonTermN A ∘Nv (hom_op_nat_iso (C := C) (∅ ▻ A)).1)).

(** The preimage respects natural equality without comparing law records. *)

(** 原像保持自然相等，不比较定律记录。 *)

Global Instance term_syntax_preimage_proper {A U : Ty B}
  : Proper (NatEq ==> @HomEq T A U) (@term_syntax_preimage A U).
Proof.
  intros α β H V [x | x]; [destruct x | destruct x].
  exact (H (∅ ▻ A) (# var_zero)).
Qed.

(** Native Yoneda reconstruction recovers the supplied map at every actual
    term, without a common-sized Hom isomorphism or new UP proof. *)

(** 原生 Yoneda 重构在每个实际项处恢复所给映射，不要求同尺寸 Hom 同构或新泛性质证明。 *)

Lemma term_syntax_image_preimage {A U : Ty B} (α : P A ⇒ P U)
  : fmap TermSyntaxF (term_syntax_preimage α) ≈N α.
Proof.
  intros Γ a.
  exact (yoneda_func_inv_func
    (α ∘Nv (SingletonTermN A ∘Nv (hom_op_nat_iso (C := C) (∅ ▻ A)).1))
    Γ (sub_empty ▻Sub a)).
Qed.

(** Reading an image at the identity variable returns its original
    singleton assignment in specified equality. *)

(** 在恒等变量处读取像，按指定相等返回原单变量赋值。 *)

Lemma term_syntax_preimage_image {A U : Ty B} (σ : @Hom T A U)
  : term_syntax_preimage (fmap TermSyntaxF σ) ≈ σ.
Proof.
  intros V [x | x]; [destruct x | destruct x].
  change (TmEq@{b e _} ((σ U var_zero)[sub_empty ▻Sub (# var_zero)]) (σ U var_zero)).
  apply tm_eq_of_eq@{b e b}.
  transitivity ((σ U var_zero)[sub_id]).
  - apply subst_ext. intros K [y | y]; [destruct y | destruct y]. reflexivity.
  - apply subst_id.
Qed.

(** Fullness stores the actual preimage operation transparently. Source
    substitutions and target natural maps keep their independent sizes. *)

(** 满性透明存储实际原像运算，源代换与目标自然映射保持各自独立尺寸。 *)

Definition term_syntax_full : is_full TermSyntaxF.
Proof.
  intros A U α. exists (term_syntax_preimage α).
  exact (term_syntax_image_preimage α).
Defined.

(** Faithfulness uses the two specified reconstruction paths. *)

(** 忠实性使用两条指定重构路径。 *)

Lemma term_syntax_faithful : is_faithful TermSyntaxF.
Proof.
  intros A U σ τ H.
  transitivity (term_syntax_preimage (fmap TermSyntaxF σ)).
  - symmetry. exact (term_syntax_preimage_image σ).
  - transitivity (term_syntax_preimage (fmap TermSyntaxF τ)).
    + exact (term_syntax_preimage_proper _ _ H).
    + exact (term_syntax_preimage_image τ).
Qed.

(** Keep the full-faithfulness package transparent so the existing generic
    indexed-image inverse can reduce through its chosen fullness witness. *)

(** 全忠实包保持透明，使已有通用索引像逆可通过选定满性见证归约。 *)

Definition term_syntax_fully_faithful : is_fully_faithful TermSyntaxF
  := (term_syntax_full, term_syntax_faithful).

End TermEmbedding.

(** ** The existing indexed-image inverse on isomorphisms

    Use the accepted representation and its actual Type-valued fullness
    witness. The general inverse functor and isomorphism preservation
    supply the data and inverse laws below. No source hom-set, object
    representative outside the image, or semantic model is changed. *)

(** ** 已有索引像逆在同构上的作用

    使用已接收表示及其实际 Type 值满性见证。通用逆函子与同构保持给出下方
    数据及逆律。不改变源 Hom、像外对象代表或语义模型。 *)

Section TermIsoReflection.
Let F : Fct T N := TermSyntaxF.
Let H : is_fully_faithful F := term_syntax_fully_faithful.
Let I := FullyFaithfulInverseF F H.

(** Reflect a given natural isomorphism with the exact generic preimages
    of its forward and supplied inverse transformations. *)

(** 用正向及所给逆自然变换的确切通用原像反射给定自然同构。 *)

Definition TermSyntaxIsoOfNat (A U : Ty B) (α : P A ≅N P U) : A ≅[T] U.
Proof.
  exists (@fmap _ _ I A U α.1).
  exact (@fct_is_iso (InducedCat T F) T I A U α.1 (nat_iso_is_iso α.1 α.2)).
Defined.

(** Image an existing syntax isomorphism, retaining its specified inverse. *)

(** 映射已有语法同构，保留其指定逆。 *)

Definition TermSyntaxIsoImage (A U : Ty B) (σ : A ≅[T] U) : P A ≅N P U
  := (fmap F σ.1; is_iso_nat_iso (fmap F σ.1) (fct_is_iso F σ.1 σ.2)).

(** Image after reflection recovers the original forward natural map by
    the already proved generic image/preimage path. *)

(** 反射后映射由已证明通用像/原像路径恢复原正向自然映射。 *)

Lemma term_iso_image_forward (A U : Ty B) (α : P A ≅N P U)
  : (TermSyntaxIsoImage A U (TermSyntaxIsoOfNat A U α)).1 ≈N α.1.
Proof. exact (fully_faithful_image_preimage F H α.1). Qed.

(** The inverse image path also retains the given inverse, not a default
    or equality between the isomorphism records. *)

(** 逆的像路径也保留所给逆，而非默认值或同构记录之间的相等。 *)

Lemma term_iso_image_inverse (A U : Ty B) (α : P A ≅N P U)
  : InvN (TermSyntaxIsoImage A U (TermSyntaxIsoOfNat A U α)).1
      (TermSyntaxIsoImage A U (TermSyntaxIsoOfNat A U α)).2 ≈N InvN α.1 α.2.
Proof.
  transitivity (fmap F (TermSyntaxIsoOfNat A U α).2.1).
  - intros Γ. reflexivity.
  - exact (fully_faithful_image_preimage F H (InvN α.1 α.2)).
Qed.

(** Reflection after imaging recovers the actual forward substitution in
    specified source equality. *)

(** 映射后反射按指定源相等恢复实际正向代换。 *)

Lemma term_iso_reflect_forward (A U : Ty B) (σ : A ≅[T] U)
  : (TermSyntaxIsoOfNat A U (TermSyntaxIsoImage A U σ)).1 ≈ σ.1.
Proof. exact (fully_faithful_preimage_image F H σ.1). Qed.

(** The source inverse path uses only pointwise equality of the given
    inverse components before the existing preimage/image law. *)

(** 源逆路径先仅使用所给逆分量的逐点相等，再使用已有原像/像律。 *)

Lemma term_iso_reflect_inverse (A U : Ty B) (σ : A ≅[T] U)
  : (TermSyntaxIsoOfNat A U (TermSyntaxIsoImage A U σ)).2.1 ≈ σ.2.1.
Proof.
  transitivity (fully_faithful_preimage F H (fmap F σ.2.1)).
  - apply fully_faithful_preimage_proper. intros Γ. reflexivity.
  - exact (fully_faithful_preimage_image F H σ.2.1).
Qed.

End TermIsoReflection.

End TermPresheafEmbedding.
