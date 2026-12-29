From Cats Require Export
  Cat.Equivalence.Cartesian.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Functor.Cartesian
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.Natural
  Cat.CatCat
  Cat.CCC.Core
  Cat.Product.Core
  Cat.Limit.Product
  Cat.Exponential.Core
  Cat.Exponential.Transport
  Cat.Exponential.Preservation
  Cat.Functor.Exponential.

Local Open Scope cat_scope.
Local Open Scope hom_scope.
Local Open Scope ob_scope.

(** * Cartesian Closed Structure along Specified Equivalences

    Exponentials are lifted through the fully faithful inverse functor.
    This uses only its product preservation, the source exponentials and the
    supplied object isomorphisms, without new choice or coherence axioms. *)

(** * 沿指定等价运输笛卡尔闭结构

    指数通过全忠实逆函子提升；仅使用其积保持性、来源指数及给定对象同构，
    不引入新的选择或相干公理。 *)

Section QuasiInvExponentials.
Context {C D : Cat} {F : Fct C D} {G : Fct D C}
  (u : G ∘F F ≅N IdF) (v : F ∘F G ≅N IdF)
  `{PC : !HasProduct C} `{EC : !HasExponential PC}.

Let PD : HasProduct D := QuasiInv_HasProduct u v.
Local Existing Instance PD.

Let HG
  : is_fully_faithful G
  := quasi_inv_fully_faithful v u.
Let GP (X Y : D)
  := right_adjoint_preserves_product (QuasiInvAdj u v)
      (product_universal (X := X) (Y := Y)).

(** The representing object uses only the two functors and the source
    exponential. Supply [F] and [G] explicitly when computing it alone. *)

(** 表示对象只依赖两个函子和来源的指数。单独计算它时显式给出 [F] 和 [G]。 *)

Definition QuasiInvExp (X Y : D)
  : D
  := F (G Y ^ G X).

(** Fullness of the inverse functor selects evaluation by lifting the
    source evaluation after the object and product comparisons. *)

(** 逆函子的满性通过对象及积比较之后的来源求值，提升并选择求值箭头。 *)

Definition quasi_inv_eval (X Y : D)
  : Hom (QuasiInvExp X Y × X) Y
  := (fst HG _ _
      (eval[G X,G Y] ∘ (u.1 (G Y ^ G X) × id)
        ∘ (preserved_product_iso G GP (QuasiInvExp X Y) X).1)).1.

(** Mapping the lifted evaluation recovers its specified comparison square. *)

(** 映射提升后的求值，恢复指定比较方形。 *)

Lemma quasi_inv_eval_fmap (X Y : D)
  : fmap G (quasi_inv_eval X Y)
    ≈ eval[G X,G Y] ∘ (u.1 (G Y ^ G X) × id)
      ∘ (preserved_product_iso G GP (QuasiInvExp X Y) X).1.
Proof. exact (fst HG _ _ _).2. Qed.

(** After inverse product comparison the image is precisely the source
    evaluation with its representing object changed by the supplied iso. *)

(** 与逆向积比较复合后，像恰为沿给定同构更换表示对象的来源求值。 *)

Lemma quasi_inv_eval_image (X Y : D)
  : exponential_image_eval G GP (quasi_inv_eval X Y)
    ≈ eval[G X,G Y] ∘ (u.1 (G Y ^ G X) × id).
Proof.
  unfold exponential_image_eval. rewrite quasi_inv_eval_fmap.
  rewrite comp_assoc,
    (snd (preserved_product_iso G GP (QuasiInvExp X Y) X).2.2),
    comp_id_r. reflexivity.
Qed.

(** Reflect the exponential universal property after changing its source
    representing object by the specified natural-isomorphism component. *)

(** 沿指定自然同构分量更换来源表示对象后，反映指数泛性质。 *)

Definition quasi_inv_exponential_universal (X Y : D)
  : is_exp X Y (QuasiInvExp X Y) (quasi_inv_eval X Y).
Proof.
  apply (fully_faithful_reflects_exponential G GP HG).
  refine (exp_eval_equiv
    (symmetry (quasi_inv_eval_image X Y)) _).
  refine (exp_apex_iso exp_universal
    (iso_symm (u.1 (G Y ^ G X); u.2 (G Y ^ G X))) _ _).
  change (eval[G X,G Y] ∘ (u.1 (G Y ^ G X) × id)
    ∘ ((u.2 (G Y ^ G X)).1 × id) ≈ eval[G X,G Y]).
  rewrite comp_assoc, <- cross_comp, (snd (u.2 (G Y ^ G X)).2),
    comp_id_l, cross_id, comp_id_r. reflexivity.
Defined.

(** Select all transported exponentials relative to the transported
    products, retaining the lifted evaluation and transpose computations. *)

(** 相对于运输后的积选择全部运输指数，保留提升求值及转置的计算。 *)

Program Definition QuasiInv_HasExponential
  : HasExponential PD
  :=
  {|exp Y X := QuasiInvExp X Y
  ; eval X Y := quasi_inv_eval X Y
  ; exp_universal X Y := quasi_inv_exponential_universal X Y
  |}.

End QuasiInvExponentials.

Arguments QuasiInvExp {_ _} _ _ {_ _} _ _.

(** ** Transport on a Fixed Category

    Use the source structure to transport all three choices. The target
    exponentials use exactly the products transported above. *)

(** ** 固定范畴上的结构运输

    由来源结构运输全部三项选择。目标上的指数恰好使用上文运输得到的积。 *)

Section ClosedTransport.
Context {C D : Cat} {F : Fct C D} {G : Fct D C}
  (u : G ∘F F ≅N IdF) (v : F ∘F G ≅N IdF)
  `{HC : !HasCC C}.

(** Keep the transported choices available on [D] without changing defaults. *)

(** 在 [D] 上提供运输后的选择，保持默认实例不变。 *)

Definition QuasiInv_HasCC
  : HasCC D
  := MakeHasCC D (QuasiInv_HasTerminal u v)
      (QuasiInv_HasProduct u v) (QuasiInv_HasExponential u v).

(** Pack the same choices when a complete category is required. *)

(** 需要完整范畴时，打包同一份选择。 *)

Definition QuasiInvCCC
  : CCC
  := CCCOfHasCC D QuasiInv_HasCC.

End ClosedTransport.

(** Transport a fixed-category structure along a specified equivalence. *)

(** 沿指定等价运输固定范畴上的结构。 *)

Definition Equivalence_HasCC {C D : Cat} (e : C ≃C D)
    `{HC : !HasCC C}
  : HasCC D
  := QuasiInv_HasCC (fst e.2.2) (snd e.2.2).

(** The packed category retains the given target and the transported data. *)

(** 打包范畴保留给定的目标范畴和运输得到的数据。 *)

Definition EquivalenceCCC {C D : Cat} (e : C ≃C D)
    `{HC : !HasCC C}
  : CCC
  := CCCOfHasCC D (Equivalence_HasCC e).

(** Full faithfulness and essential surjectivity make the canonical
    exponential comparison invertible between any two specified CCC choices.
    Candidate uniqueness identifies its forward arrow with the usual curry. *)

(** 对任意两侧指定 CCC 选择，全忠实性和本质满性使规范指数比较可逆。
    候选唯一性将其正向箭头确定为通常的柯里化。 *)

Program Definition FullyFaithful_IsCCCF {C D : CCC} {F : Fct C D}
    (HF : is_fully_faithful F) (HS : is_essentially_surjective F)
    `{HP : !IsCartF F}
  : IsCCCF F
  :=
  {|IsCCCF_preservesTerminal := IsCartF_preservesTerminal HP
  ; IsCCCF_preservesProduct := IsCartF_preservesProduct HP
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  apply (exp_cmp_is_iso F fct_product).
  exact (equivalence_preserves_exponential F HF HS
    fct_product eval[X,Y] exp_universal).
Defined.

(** ** Preservation for Arbitrary Choices

    Fix a quasi-inverse pair between two cartesian closed categories.
    The chosen structure on [D] need not come from [QuasiInvCCC]. *)

(** ** 任意选择下的保持性

    固定两个笛卡尔闭范畴之间的一对拟逆函子。[D] 上的选定结构无须
    来自 [QuasiInvCCC]。 *)

Section ClosedPreservation.
Context {C D : CCC} {F : Fct C D} {G : Fct D C}
  (u : G ∘F F ≅N IdF) (v : F ∘F G ≅N IdF).

(** The cartesian preservation witness determines the comparison for [F]. *)

(** 笛卡尔保持见证确定 [F] 的比较映射。 *)

Definition QuasiInv_IsCCCF
  : IsCCCF F
  := FullyFaithful_IsCCCF (quasi_inv_fully_faithful u v)
      (quasi_inv_essentially_surjective v)
      (HP := QuasiInv_IsCartF u v).

(** Bundle this preservation without changing the specified functor. *)

(** 打包此保持性，不改变指定函子。 *)

Definition QuasiInvCCCF
  : CCCFct C D
  := CCCFctOfIsCCCF F QuasiInv_IsCCCF.

End ClosedPreservation.

(** The forward equivalence is a CCC functor into its transported model. *)

(** 正向等价是进入运输模型的 CCC 函子。 *)

Definition EquivalenceCCCF {C : CCC} {D : Cat} (e : (C : Cat) ≃C D)
  : CCCFct C (EquivalenceCCC e)
  := QuasiInvCCCF (D := EquivalenceCCC e)
      (fst e.2.2) (snd e.2.2).

(** Its specified inverse is a CCC functor back to the source model. *)

(** 指定逆是返回来源模型的 CCC 函子。 *)

Definition EquivalenceInvCCCF {C : CCC} {D : Cat}
    (e : (C : Cat) ≃C D)
  : CCCFct (EquivalenceCCC e) C
  := QuasiInvCCCF (C := EquivalenceCCC e)
      (snd e.2.2) (fst e.2.2).

(** An equivalence lifts to an isomorphism of the given CCCs.
    Both functors retain their original action. Their inverse
    laws already have the equality required by [CCCCat]. *)

(** 等价可提升为给定笛卡尔闭范畴之间的同构。两个函子保留
    原有作用，互逆律已使用 [CCCCat] 要求的相等。 *)

Definition EquivalenceCCCIso {C D : CCC}
    (e : (C : Cat) ≅[CatCat] (D : Cat))
  : C ≅[CCCCat] D.
Proof.
  destruct e as [F [G [u v]]].
  exists (@QuasiInvCCCF C D F G u v),
    (@QuasiInvCCCF D C G F v u).
  split; [exact u|exact v].
Defined.
