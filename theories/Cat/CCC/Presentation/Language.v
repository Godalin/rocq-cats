From Cats Require Export
  Cat.CCC.Presentation.Interpretation.
From Cats Require Import
  SimpleType.Semantics
  Cat.Core
  Cat.Isomorphism
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Induced
  Cat.CatCat
  Cat.Natural
  Cat.Equivalence.CCC
  Cat.CCC.Category.

#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.

(** * The Internal Language of a CCC

    Name each object and each arrow between interpreted
    types. Declare two expressions equal when their
    denotations agree in the given category. *)

(** * 笛卡尔闭范畴的内部语言

    给每个对象及解释类型间的每个箭头命名。
    两个表达式在给定范畴中解释相等时，声明它们相等。 *)

Section Language.
Context (C : CCC).
Let obj (x : C) := x.

Definition InternalSignature
  : Signature
  := MakeSignature C
    {|primitive X Y := Hom (TyI obj X) (TyI obj Y)|}.

Let denote (X Y : Ty InternalSignature)
    (c : primitive X Y)
  : Hom (TyI obj X) (TyI obj Y)
  := c.

Definition InternalLanguage
  : LambdaTheory
  := MakeLambdaTheory InternalSignature
    {|equation X Y f g :=
        expr_interp (S := InternalSignature) obj denote f
        ≈ expr_interp (S := InternalSignature) obj denote g|}.

Definition InternalEvalF
  : Fct (ExprCat InternalLanguage) C
  := ExprInterpretF (T := InternalLanguage)
    obj denote (λ _ _ _ _ h, h).

Lemma internal_reflect {X Y : ExprCat InternalLanguage}
    {f g : Hom X Y}
    (h : fmap InternalEvalF f ≈ fmap InternalEvalF g)
  : f ≈ g.
Proof. apply ee_given. exact h. Qed.

#[program]
Definition InternalQuoteF
  : Fct C (ExprCat InternalLanguage)
  := MakeFct
    {|fobj := ty_base
    ; fmap X Y f := @e_prim InternalSignature
        (ty_base X) (ty_base Y) f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g h. apply ee_given. exact h. Qed.
Next Obligation. apply internal_reflect. reflexivity. Qed.
Next Obligation. apply internal_reflect. reflexivity. Qed.

(** An interpreted code and its name need not be equal
    types. Naming the identity gives comparison arrows
    in both directions. *)

(** 解释所得对象的名字与原编码不必相等。
    为恒等箭头命名即可得到两个方向的比较箭头。 *)

Definition internal_comparison (X : Ty InternalSignature)
  : @Expr InternalSignature (ty_base (TyI obj X)) X
  := @e_prim InternalSignature (ty_base (TyI obj X)) X
    (@Cat.Core.id C (TyI obj X)).

Definition internal_comparison_inv (X : Ty InternalSignature)
  : @Expr InternalSignature X (ty_base (TyI obj X))
  := @e_prim InternalSignature X (ty_base (TyI obj X))
    (@Cat.Core.id C (TyI obj X)).

Definition InternalCategoryIso
  : ExprCat InternalLanguage ≅[CatCat] C.
Proof.
  exists (CatCatHom InternalEvalF), (CatCatHom InternalQuoteF).
  split.
  - unshelve notypeclasses refine
      (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
    + exact internal_comparison.
    + intros X Y f. apply internal_reflect.
      change (id ∘ fmap InternalEvalF f ≈ fmap InternalEvalF f ∘ id).
      rewrite comp_id_l, comp_id_r. reflexivity.
    + intro X. exists (internal_comparison_inv X).
      split; apply internal_reflect; apply comp_id_l.
  - unshelve notypeclasses refine
      (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
    + exact (λ X, id).
    + intros X Y f. change (id ∘ f ≈ f ∘ id).
      rewrite comp_id_l, comp_id_r. reflexivity.
    + intro X. exists id. split; apply comp_id_l.
Defined.

Definition InternalLanguage_iso
  : ExprCCC InternalLanguage ≅[CCCCat] C
  := EquivalenceCCCIso InternalCategoryIso.

End Language.

(** * Weak Translations

    A translation acts on all type expressions and all terms.
    It preserves equations, identity and substitution, and
    preserves truth, conjunction and implication up to the
    canonical comparisons. Translation equality is natural
    isomorphism. *)

(** * 弱翻译

    翻译作用于所有类型表达式和项。它保持等式、恒等和代换，
    并在规范比较同构下保持真、合取与蕴含。
    翻译按自然同构比较。 *)

(** Bound labels, primitives, equations and category laws by
    [b], [h], [e] and [l]. At the outer level the arrows are
    functors carrying preservation data, while their equality
    uses natural isomorphisms. Keep [e] separate from [l]. *)

(** 用 [b]、[h]、[e]、[l] 分别约束标签、原始运算、方程和范畴律。
    外层箭头携带保结构数据，箭头相等只用自然同构。
    分别保留 [e] 和 [l] 两个界。 *)

Definition WeakLambdaTheoryCat@{b h e l +}
  : Cat
  := @InducedCat CCCCat@{_ l e l b h e l _ _ e}
    LambdaTheory@{h b e} ExprCCC.

Definition SyntaxF@{b h e l +}
  : Fct WeakLambdaTheoryCat CCCCat@{_ l e l b h e l _ _ e}
  := @InducedInclusionF CCCCat@{_ l e l b h e l _ _ e}
    LambdaTheory@{h b e} ExprCCC@{h b e b h e l}.

Definition LanguageF@{b h e l +}
  : Fct CCCCat@{_ l e l b h e l _ _ e} WeakLambdaTheoryCat
  := @InducedRepresentativesF CCCCat@{_ l e l b h e l _ _ e}
    LambdaTheory@{h b e} ExprCCC@{h b e b h e l}
    InternalLanguage InternalLanguage_iso.

Definition TheoryLanguageIso@{b h e l +}
  : WeakLambdaTheoryCat@{b h e l _ _ _}
    ≅[CatCat] CCCCat@{_ l e l b h e l _ _ e}.
Proof.
  exists SyntaxF, LanguageF. split.
  - exact (@induced_unit_nat_iso CCCCat@{_ l e l b h e l _ _ e}
      LambdaTheory@{h b e} ExprCCC@{h b e b h e l}
      InternalLanguage InternalLanguage_iso).
  - exact (@induced_counit_nat_iso CCCCat@{_ l e l b h e l _ _ e}
      LambdaTheory@{h b e} ExprCCC@{h b e b h e l}
      InternalLanguage InternalLanguage_iso).
Defined.

(** On atomic names this construction computes the action of
    the original functor without transport. *)

(** 在原子名字上，此构造无需搬运，直接计算出原函子的作用。 *)

Lemma LanguageF_on_arrow {C D : CCC} (F : CCCFct C D)
    {X Y : C} (f : Hom X Y)
  : fmap (fmap LanguageF F) (fmap (InternalQuoteF C) f)
    ≈ fmap (InternalQuoteF D) (fmap F f).
Proof. reflexivity. Qed.
