From Cats Require Import
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.

(** * Naturality and Coherence of Syntax Currying *)

(** * 语法柯里化的自然性与相干性 *)

(** ** Parameter substitution and result maps

    Use the accepted representable-parameter correspondence at its same
    common Hom bound. Evaluation equations determine the comparisons by
    its existing uniqueness theorem. This does not enlarge the parameter
    class or change any semantic model. *)

(** ** 参数代入与结果映射

    在同一共同 Hom 界使用已接收的可表参数对应，求值方程通过其已有唯一性
    决定比较。不扩大参数类别，也不改变任何语义模型。 *)

Section TermCurryNaturality.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Local Instance term_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.

(** Postcompose a function's actual result, using the selected original
    lambda transpose rather than selecting another function representation. *)

(** 用选定的原 λ 转置后合成函数的实际结果，不另选函数表示。 *)

Definition TermCodomainMapN (A U V : Ty B) (g : P U ⇒ P V)
  : P (ty_arr A U) ⇒ P (ty_arr A V)
  := TermRepresentableCurryN (ty_arr A U) A V (g ∘Nv TermApplicationN A U).

(** The accepted beta law describes application of the mapped function. *)

(** 已接收 β 律描述映射后函数的应用。 *)

Lemma term_codomain_map_β (A U V : Ty B) (g : P U ⇒ P V)
    {Γ : Ctx B} (f : Tm Γ (ty_arr A U)) (a : Tm Γ A)
  : TmEq@{b e _} (tm_app (TermCodomainMapN A U V g Γ f) a) (g Γ (tm_app f a)).
Proof.
  exact (term_representable_curry_β (ty_arr A U) A V
    (g ∘Nv TermApplicationN A U) f a).
Qed.

(** Respectfulness follows from the already derived curry congruence. *)

(** 保相等性来自已导出的柯里化同余。 *)

Global Instance term_codomain_map_proper (A U V : Ty B)
  : Proper (NatEq ==> NatEq) (TermCodomainMapN A U V).
Proof.
  intros g h H.
  refine (term_representable_curry_proper (ty_arr A U) A V
    (g ∘Nv TermApplicationN A U) (h ∘Nv TermApplicationN A U) _).
  intros Γ [f a]. exact (H Γ (tm_app f a)).
Qed.

(** Mapping the identity is naturally the identity, although the stored
    syntax may still be eta expanded. *)

(** 映射恒等按自然相等为恒等，尽管存储语法仍可能作 η 展开。 *)

Lemma term_codomain_map_id (A U : Ty B)
  : TermCodomainMapN A U U IdN ≈N IdN.
Proof.
  symmetry. refine (term_representable_curry_unique (ty_arr A U) A U
    (IdN ∘Nv TermApplicationN A U) IdN _).
  intros Γ [f a]. reflexivity.
Qed.

(** Mapping a result composite agrees with composing the two selected maps. *)

(** 映射结果复合与复合两个选定映射一致。 *)

Lemma term_codomain_map_comp (A U V W : Ty B) (g : P U ⇒ P V) (h : P V ⇒ P W)
  : TermCodomainMapN A U W (h ∘Nv g) ≈N
      (TermCodomainMapN A V W h ∘Nv TermCodomainMapN A U V g).
Proof.
  symmetry. refine (term_representable_curry_unique (ty_arr A U) A W
    ((h ∘Nv g) ∘Nv TermApplicationN A U)
    (TermCodomainMapN A V W h ∘Nv TermCodomainMapN A U V g) _).
  intros Γ [f a].
  exact (tm_eq_trans
    (term_codomain_map_β A V W h (TermCodomainMapN A U V g Γ f) a)
    (func_proper (h Γ) _ _ (term_codomain_map_β A U V g f a))).
Qed.

(** Curry commutes with arbitrary natural changes of its term parameter. *)

(** 柯里化与项参数的任意自然变换交换。 *)

Lemma term_curry_parameter (Y Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (k : P Y ⇒ P Z)
  : TermRepresentableCurryN Y A U (α ∘Nv PointwiseProductN k IdN) ≈N
      (TermRepresentableCurryN Z A U α ∘Nv k).
Proof.
  symmetry. refine (term_representable_curry_unique Y A U
    (α ∘Nv PointwiseProductN k IdN) (TermRepresentableCurryN Z A U α ∘Nv k) _).
  intros Γ [y a]. exact (term_representable_curry_β Z A U α (k Γ y) a).
Qed.

(** The identity parameter path uses the original natural-composition unit. *)

(** 恒等参数路径使用原自然复合单位律。 *)

Lemma term_curry_parameter_id (Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
  : TermRepresentableCurryN Z A U (α ∘Nv PointwiseProductN IdN IdN) ≈N
      TermRepresentableCurryN Z A U α.
Proof.
  transitivity (TermRepresentableCurryN Z A U α ∘Nv IdN).
  - exact (term_curry_parameter Z Z A U α IdN).
  - exact (@comp_id_r N _ _ (TermRepresentableCurryN Z A U α)).
Qed.

(** A composite parameter has the same path as two successive changes;
    the associativity boundary is the existing functor-category law. *)

(** 复合参数与两次相继变换有相同路径，结合边界为已有函子范畴律。 *)

Lemma term_curry_parameter_comp (X Y Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (k : P Y ⇒ P Z) (j : P X ⇒ P Y)
  : TermRepresentableCurryN X A U (α ∘Nv PointwiseProductN (k ∘Nv j) IdN) ≈N
      ((TermRepresentableCurryN Z A U α ∘Nv k) ∘Nv j).
Proof.
  transitivity (TermRepresentableCurryN Z A U α ∘Nv (k ∘Nv j)).
  - exact (term_curry_parameter X Z A U α (k ∘Nv j)).
  - symmetry. exact (@comp_assoc N _ _ _ _ (TermRepresentableCurryN Z A U α) k j).
Qed.

(** Curry commutes with postcomposition of its result through the actual
    codomain map, without equality of the chosen lambda terms. *)

(** 柯里化通过实际余域映射与结果后合成交换，不要求选定 λ 项相等。 *)

Lemma term_curry_result (Z A U V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (g : P U ⇒ P V)
  : TermRepresentableCurryN Z A V (g ∘Nv α) ≈N
      (TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α).
Proof.
  symmetry. refine (term_representable_curry_unique Z A V (g ∘Nv α)
    (TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α) _).
  intros Γ [z a].
  exact (tm_eq_trans
    (term_codomain_map_β A U V g (TermRepresentableCurryN Z A U α Γ z) a)
    (func_proper (g Γ) _ _ (term_representable_curry_β Z A U α z a))).
Qed.

(** The mixed square retains the displayed vertical association. Parameter
    and result naturality compare its selected paths by natural equality,
    not equality of coherence witnesses. *)

(** 混合方形保留所示垂直结合；参数与结果自然性按自然相等比较选定路径，
    而非要求相干见证相等。 *)

Lemma term_curry_mixed (Y Z A U V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (k : P Y ⇒ P Z) (g : P U ⇒ P V)
  : TermRepresentableCurryN Y A V ((g ∘Nv α) ∘Nv PointwiseProductN k IdN) ≈N
      ((TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α) ∘Nv k).
Proof.
  transitivity (TermRepresentableCurryN Z A V (g ∘Nv α) ∘Nv k).
  - exact (term_curry_parameter Y Z A V (g ∘Nv α) k).
  - apply nat_comp_proper; [exact (term_curry_result Z A U V α g) | reflexivity].
Qed.

End TermCurryNaturality.
