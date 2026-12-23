From Cats Require Import
  STLC.TermCurrySubstitution
  STLC.TermBinarySubstitution
  STLC.TermBinaryRecovery
  STLC.TermFunctionMap
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TermEmbedding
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

(** * Two-Way Transposition of Natural Syntax Maps *)

(** * 自然语法映射的双向转置 *)

(** ** The same selected curry with its actual inverse

    Only syntax term presheaves are parameters. Both natural Hom setoids
    belong to the same existing functor category; no source substitution
    Hom is forced into this common native size. Beta and the accepted
    uniqueness give both paths without rebuilding a universal property. *)

(** ** 同一选定柯里化及其实际逆

    参数仅为语法项预层。两个自然 Hom 广集属于同一已有函子范畴，不将源
    代换 Hom 强制放入此共同原生大小。β 及已接收唯一性给出两条路径，
    不重新建立泛性质。 *)

Section TermTransposition.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance set_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance syntax_products : HasProduct T := TyCat_HasProduct B.
Local Instance syntax_exponentials : HasExponential syntax_products := TyCat_HasExponential B.

(** Uncurry by original application, retaining the supplied natural map. *)

(** 由原应用反柯里化，保留所给自然映射。 *)

Definition TermUncurryN (Z A U : Ty B) (k : P Z ⇒ P (ty_arr A U))
  : PointwiseProductF (P Z) (P A) ⇒ P U
  := TermApplicationN A U ∘Nv PointwiseProductN k IdN.

(** Respectfulness follows from application congruence. *)

(** 保相等性来自应用同余。 *)

Global Instance term_uncurry_proper (Z A U : Ty B)
  : Proper (NatEq ==> NatEq) (TermUncurryN Z A U).
Proof. intros k j H Γ [z a]. exact (tm_eq_app (H Γ z) (tm_eq_refl a)). Qed.

(** The first path is the already accepted selected curry beta law. *)

(** 第一条路径为已接收选定柯里化 β 律。 *)

Lemma term_uncurry_curry (Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
  : TermUncurryN Z A U (TermRepresentableCurryN Z A U α) ≈N α.
Proof. exact (term_representable_curry_nat_β Z A U α). Qed.

(** The second path uses the existing uniqueness at the supplied map. *)

(** 第二条路径在所给映射处使用已有唯一性。 *)

Lemma term_curry_uncurry (Z A U : Ty B) (k : P Z ⇒ P (ty_arr A U))
  : TermRepresentableCurryN Z A U (TermUncurryN Z A U k) ≈N k.
Proof.
  symmetry. exact (term_representable_curry_unique Z A U (TermUncurryN Z A U k) k (reflexivity _)).
Qed.

(** Package the original curry as a respectful map of natural Hom setoids. *)

(** 将原柯里化打包为自然 Hom 广集之间的保相等映射。 *)

Program Definition TermCurryResp (Z A U : Ty B)
  : @HomSet N (PointwiseProductF (P Z) (P A)) (P U) →r
      @HomSet N (P Z) (P (ty_arr A U))
  := MakeFunS_resp
    {|resp_func := TermRepresentableCurryN Z A U
    ; resp_proper := term_representable_curry_proper Z A U
    |}.

(** Package the actual application-based inverse, without changing its data. *)

(** 打包基于实际应用的逆，不改变其数据。 *)

Program Definition TermUncurryResp (Z A U : Ty B)
  : @HomSet N (P Z) (P (ty_arr A U)) →r
      @HomSet N (PointwiseProductF (P Z) (P A)) (P U)
  := MakeFunS_resp
    {|resp_func := TermUncurryN Z A U
    ; resp_proper := term_uncurry_proper Z A U
    |}.

(** The native natural-Hom comparison stores precisely these two operations. *)

(** 原生自然 Hom 比较恰存储这两个运算。 *)

Definition TermCurryHomIso (Z A U : Ty B)
  : @HomSet N (PointwiseProductF (P Z) (P A)) (P U) ≅[SetCat]
      @HomSet N (P Z) (P (ty_arr A U)).
Proof.
  exists (TermCurryResp Z A U), (TermUncurryResp Z A U). split.
  - exact (term_uncurry_curry Z A U).
  - exact (term_curry_uncurry Z A U).
Defined.

(** The inverse direction is natural in all three original syntax changes. *)

(** 逆方向对于三种原语法换元自然。 *)

Lemma term_uncurry_change (Z A U Y D V : Ty B)
    (k : P Z ⇒ P (ty_arr A U)) (p : P Y ⇒ P Z) (q : P D ⇒ P A) (r : P U ⇒ P V)
  : TermUncurryN Y D V ((TermFunctionMapN A D U V q r ∘Nv k) ∘Nv p) ≈N
      TermBinaryChangeN Z A U Y D V (TermUncurryN Z A U k) p q r.
Proof. intros Γ [y d]. exact (term_function_map_β A D U V q r (k Γ (p Γ y)) d). Qed.

(** Recovery of uncurrying agrees with original source uncurrying. Only
    the existing source beta and accepted recovery/curry square are used. *)

(** 反柯里化的恢复与原源反柯里化相等；仅使用已有源 β 及已接收恢复/柯里化方形。 *)

Lemma term_uncurry_binary_sub (Z A U : Ty B) (k : P Z ⇒ P (ty_arr A U))
  : TermBinarySub Z A U (TermUncurryN Z A U k) ≈
      @uncurry T syntax_products syntax_exponentials A U Z (term_syntax_preimage k).
Proof.
  transitivity (@uncurry T syntax_products syntax_exponentials A U Z
    (@curry T syntax_products syntax_exponentials A U Z (TermBinarySub Z A U (TermUncurryN Z A U k)))).
  - symmetry. exact (@exp_β T syntax_products syntax_exponentials A U Z
      (TermBinarySub Z A U (TermUncurryN Z A U k))).
  - refine (@exp_uncurry_proper T syntax_products syntax_exponentials A U Z _ _ _).
    transitivity (term_syntax_preimage (TermRepresentableCurryN Z A U (TermUncurryN Z A U k))).
    + symmetry. exact (term_binary_curry_sub Z A U (TermUncurryN Z A U k)).
    + exact (@term_syntax_preimage_proper B Z (ty_arr A U) _ _ (term_curry_uncurry Z A U k)).
Qed.

End TermTransposition.
