From Cats Require Export
  Cat.Equivalence.Cartesian.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Functor.ProductPreservation
  Cat.Functor.Cartesian
  Cat.CCC.Functor
  Cat.Natural
  Cat.CatCat
  Cat.CCC.Core
  Cat.Product.Core
  Cat.Limit.Product
  Cat.Exponential.Core
  Cat.Exponential.Transport
  Cat.Exponential.Preservation
  Cat.Functor.ExponentialPreservation.

(** * Cartesian Closed Structure along Specified Equivalences

    Exponentials are lifted through the fully faithful inverse functor.
    This uses only its product preservation, the source exponentials and the
    supplied object isomorphisms, without new choice or coherence axioms. *)

(** * 沿指定等价运输笛卡尔闭结构

    指数通过全忠实逆函子提升；仅使用其积保持性、来源指数及给定对象同构，
    不引入新的选择或相干公理。 *)

Local Open Scope cat_scope.
Local Open Scope hom_scope.

Section QuasiInverseExponentials.
Context {C D : Cat} (F : Fct C D) (G : Fct D C)
    (u : (G ∘F F) ≅N IdF) (v : (F ∘F G) ≅N IdF)
    `{PC : !HasProduct C} `{EC : !HasExponential PC}.

Let PD
  : HasProduct D
  := QuasiInverseHasProduct F G u v.
Local Existing Instance PD.

Let HG
  : is_fully_faithful G
  := quasi_inverse_fully_faithful G F v u.
Let GP
  := λ X Y, right_adjoint_preserves_product
    (QuasiInverseAdj F G u v) (@product_universal D PD X Y).

(** The transported representing object is the forward image of the
    exponential of the two inverse-image objects. *)

(** 运输后的表示对象是两个逆像对象之指数的正向像。 *)

Definition QuasiInverseExp (X Y : @Ob D)
  : @Ob D
  := F ((G Y ^ G X)%ob).

(** Fullness of the inverse functor selects evaluation by lifting the
    source evaluation after the object and product comparisons. *)

(** 逆函子的满性通过对象及积比较之后的来源求值，提升并选择求值箭头。 *)

Definition quasi_inverse_eval (X Y : @Ob D)
  : Hom (QuasiInverseExp X Y × X) Y
  := (fst HG _ _
      ((@Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y) ∘
        (u.1 ((G Y ^ G X)%ob) × id)) ∘
        (preserved_product_iso G GP (QuasiInverseExp X Y) X).1)).1.

(** Mapping the lifted evaluation recovers its specified comparison square. *)

(** 映射提升后的求值，恢复指定比较方形。 *)

Lemma quasi_inverse_eval_fmap (X Y : @Ob D)
  : fmap G (quasi_inverse_eval X Y) ≈
      (@Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y) ∘
        (u.1 ((G Y ^ G X)%ob) × id)) ∘
        (preserved_product_iso G GP (QuasiInverseExp X Y) X).1.
Proof. exact (fst HG _ _ _).2. Qed.

(** After inverse product comparison the image is precisely the source
    evaluation with its representing object changed by the supplied iso. *)

(** 与逆向积比较复合后，像恰为沿给定同构更换表示对象的来源求值。 *)

Lemma quasi_inverse_eval_image (X Y : @Ob D)
  : exponential_image_eval G GP (quasi_inverse_eval X Y) ≈
      @Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y) ∘
        (u.1 ((G Y ^ G X)%ob) × id).
Proof.
  unfold exponential_image_eval. rewrite quasi_inverse_eval_fmap.
  pose (i := preserved_product_iso G GP (QuasiInverseExp X Y) X).
  change (((@Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y) ∘
    (u.1 ((G Y ^ G X)%ob) × id)) ∘ i.1) ∘ i.2.1 ≈
      @Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y) ∘
        (u.1 ((G Y ^ G X)%ob) × id)).
  rewrite comp_assoc, (snd i.2.2), comp_id_r. reflexivity.
Qed.

(** Reflect the exponential universal property after changing its source
    representing object by the specified natural-isomorphism component. *)

(** 沿指定自然同构分量更换来源表示对象后，反映指数泛性质。 *)

Definition quasi_inverse_exponential_universal (X Y : @Ob D)
  : is_exp X Y (QuasiInverseExp X Y) (quasi_inverse_eval X Y).
Proof.
  apply (fully_faithful_reflects_exponential G GP HG).
  refine (exp_eval_equiv
    (symmetry (quasi_inverse_eval_image X Y)) _).
  refine (exp_apex_iso
    (@exp_universal C PC EC (G X) (G Y))
    (iso_symm (u.1 ((G Y ^ G X)%ob); u.2 ((G Y ^ G X)%ob))) _ _).
  change ((@Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y) ∘
    (u.1 ((G Y ^ G X)%ob) × id)) ∘
      ((u.2 ((G Y ^ G X)%ob)).1 × id) ≈
        @Cats.Cat.Exponential.Core.eval C PC EC (G X) (G Y)).
  rewrite comp_assoc, <- cross_comp, (snd (u.2 ((G Y ^ G X)%ob)).2),
    comp_id_l, cross_id, comp_id_r. reflexivity.
Defined.

(** Select all transported exponentials relative to the transported
    products, retaining the lifted evaluation and transpose computations. *)

(** 相对于运输后的积选择全部运输指数，保留提升求值及转置的计算。 *)

Program Definition QuasiInverseHasExponential
  : HasExponential PD
  :=
  {|exp Y X := QuasiInverseExp X Y
  ; eval X Y := quasi_inverse_eval X Y
  ; exp_universal X Y := quasi_inverse_exponential_universal X Y
  |}.

End QuasiInverseExponentials.

(** Assemble the three transported choices explicitly. Importing this
    construction does not select any concrete model globally. *)

(** 显式组合三个运输选择；导入此构造不会全局选定任何具体模型。 *)

Definition QuasiInverseCCC {C : CCC} {D : Cat}
    (F : Fct C D) (G : Fct D C)
    (u : (G ∘F F) ≅N IdF) (v : (F ∘F G) ≅N IdF)
  : CCC
  := CCCOfCartCat
      (MakeCartCat D
        (@QuasiInverseHasTerminal C D F G u v (hasTerminal C))
        (@QuasiInverseHasProduct C D F G u v (hasProduct C)))
      (@QuasiInverseHasExponential C D F G u v
        (hasProduct C) (hasExponential C)).

(** The ordinary equivalence presentation gives the same explicit choice. *)

(** 通常的等价呈现给出同一个显式选择。 *)

Definition EquivalenceCCC {C : CCC} {D : Cat} (e : (C : Cat) ≃C D)
  : CCC
  := QuasiInverseCCC (C := C) e.1 e.2.1 (fst e.2.2) (snd e.2.2).

(** Full faithfulness and essential surjectivity make the canonical
    exponential comparison invertible between any two specified CCC choices.
    Candidate uniqueness identifies its forward arrow with the usual curry. *)

(** 对任意两侧指定 CCC 选择，全忠实性和本质满性使规范指数比较可逆。
    候选唯一性将其正向箭头确定为通常的柯里化。 *)

Program Definition FullyFaithfulIsCCCF {C D : CCC} (F : Fct C D)
    (HF : is_fully_faithful F) (HS : is_essentially_surjective F)
    (HP : IsCartF F (hasTerminal C) (hasProduct C))
  : IsCCCF F
  :=
  {|IsCCCF_isCartF := HP
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  apply (exp_cmp_is_iso F (fct_product (F := F))).
  exact (@equivalence_preserves_exponential C D F HF HS
    (hasProduct C) (hasProduct D) (fct_product (F := F))
    X Y (@exp C (hasProduct C) (hasExponential C) Y X) eval
    (@exp_universal C (hasProduct C) (hasExponential C) X Y)).
Defined.

(** Either quasi-inverse preserves any specified source/target CCC choices,
    including the choices produced by [QuasiInverseCCC]. *)

(** 任一拟逆都保持两侧任意指定 CCC 选择，包括 [QuasiInverseCCC] 的选择。 *)

Definition QuasiInverseIsCCCF {C D : CCC}
    (F : Fct C D) (G : Fct D C)
    (u : (G ∘F F) ≅N IdF) (v : (F ∘F G) ≅N IdF)
  : IsCCCF F
  := FullyFaithfulIsCCCF F (quasi_inverse_fully_faithful F G u v)
      (quasi_inverse_essentially_surjective F G v)
      (@QuasiInverseIsCartF C D F G u v
        (hasTerminal C) (hasProduct C)).

(** Bundle this preservation without changing the specified functor. *)

(** 打包此保持性，不改变指定函子。 *)

Definition QuasiInverseCCCF {C D : CCC}
    (F : Fct C D) (G : Fct D C)
    (u : (G ∘F F) ≅N IdF) (v : (F ∘F G) ≅N IdF)
  : CCCFct C D
  := CCCFctOfIsCCCF F (QuasiInverseIsCCCF F G u v).

(** The forward equivalence is a CCC functor into its transported model. *)

(** 正向等价是进入运输模型的 CCC 函子。 *)

Definition EquivalenceCCCF {C : CCC} {D : Cat} (e : (C : Cat) ≃C D)
  : CCCFct C (EquivalenceCCC (C := C) e)
  := QuasiInverseCCCF (C := C) (D := EquivalenceCCC (C := C) e)
      e.1 e.2.1 (fst e.2.2) (snd e.2.2).

(** Its specified inverse is a CCC functor back to the source model. *)

(** 指定逆是返回来源模型的 CCC 函子。 *)

Definition EquivalenceInverseCCCF {C : CCC} {D : Cat}
    (e : (C : Cat) ≃C D)
  : CCCFct (EquivalenceCCC (C := C) e) C
  := QuasiInverseCCCF (C := EquivalenceCCC (C := C) e) (D := C)
      e.2.1 e.1 (snd e.2.2) (fst e.2.2).
