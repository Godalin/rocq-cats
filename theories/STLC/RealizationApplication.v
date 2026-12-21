From Cats Require Export
  STLC.RealizationCartesian.
From Cats Require Import
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  STLC.CategoricalGluing
  Cat.Exponential.Core
  Cat.Core
  Cat.Natural
  Cat.Diagram.Core
  Cat.Terminal
  Cat.Induced
  Cat.Isomorphism
  Cat.Product.Transport
  Cat.Product.Core
  Cat.Comma.Isomorphism
  Cat.Gluing.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Functor.Cartesian
  Instance.Set.Core
  Instance.Set.Lift
  Instance.Set.Product
  Instance.Set.Terminal.

(** * Application on the Original Realization Objects

    Application uses the stored arrow realization witness. It supplies an
    evaluation square, not an exponential universal property. *)

(** * 原实现对象上的应用

    应用使用已存的函数实现见证，提供求值方形，而非指数泛性质。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_ren_scope.

(** ** The Original Objects and Their Selected Projections

    Bind each original categorical relation object once and read its
    actual projections. Semantic and equation bounds remain independent;
    no reconstructed functor or commuting-law records are compared. *)

(** ** 原对象及其选定投影

    绑定每个原范畴关系对象并读取其实际投影。语义与等式界限保持独立；
    不比较重建的函子或交换律记录。 *)

Section RealizationApplication.
Universes b r s l e u p.
Constraint b <= e.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Local Instance pointwise_products : HasProduct P
  := @FctCat_HasProduct _ _ SetCat_HasProduct.
Local Instance pointwise_terminal : HasTerminal P
  := @FctCat_HasTerminal _ _ SetCat_HasTerminal.
Let G := Gluing (@IdF P).
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let S (A : Ty B) := comma_right_ob (O A).
Let R (A : Ty B) := comma_left_ob (O A).
Let products (X Y : P) := @product_universal P pointwise_products X Y.
Local Instance gluing_products : HasProduct G := Gluing_HasProduct IdF products.
Local Instance gluing_terminal : HasTerminal G := Gluing_HasTerminal IdF.

(** Syntactic application is natural in renaming worlds. *)

(** 语法应用关于重命名世界自然。 *)

Program Definition RealizationSyntaxAppN (A U : Ty B)
  : PointwiseProductF (S (ty_arr A U)) (S A) ⇒ S U
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z := Lift (tm_app (lower (fst z)) (lower (snd z)))|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros [[t] [a]] [[v] [c]] [[h] [k]]. refine {|lower := _|}.
  exact (tm_eq_app h k).
Qed.
Next Obligation. intros [[t] [a]]. refine {|lower := _|}. reflexivity. Qed.

(** Apply both stored values and use the function realization witness at
    the current world. No relation evidence is discarded from the carrier. *)

(** 应用两边所存的值，在当前世界使用函数实现见证；载体不丢弃关系证据。 *)

Program Definition RealizationAppN (A U : Ty B)
  : PointwiseProductF (R (ty_arr A U)) (R A) ⇒ R U
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
          ((Lift (tm_app (lower (fst (fst z).1)) (lower (fst (snd z).1))),
            {|lower := kripke_eval (SemF A) (SemF U)
              (lower (snd (fst z).1)) (lower (snd (snd z).1))|}); _)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  destruct z as [[[[t] [v]] h] [[[a] [w]] k]].
  exact (realizes_tm_eq U Γ _ _ _
    (tm_eq_app (tm_eq_of_eq (rename_id t)) (tm_eq_refl a))
    (h Γ idRen a w k)).
Defined.
Next Obligation.
  intros [[[[t] [v]] h] [[[a] [w]] k]]
    [[[[t'] [v']] h'] [[[a'] [w']] k']] [[[ht] [hv]] [[ha] [hw]]].
  split; refine {|lower := _|}.
  - exact (tm_eq_app ht ha).
  - apply kripke_eval_proper; assumption.
Qed.
Next Obligation.
  intros [[[[t] [v]] h] [[[a] [w]] k]].
  split; refine {|lower := _|}.
  - reflexivity.
  - symmetry. exact (kripke_eval_reindex (SemF A) (SemF U) f v w).
Qed.

(** The left and base applications commute with the actual syntax
    projection. The chosen product cone is the original ambient one. *)

(** 两个应用与实际语法投影交换，积锥选用原环境结构。 *)

Program Definition RealizationGluingAppM (A U : Ty B)
  : @Hom G (O (ty_arr A U) × O A) (O U)
  :=
  {|CommaHom_commaSides :=
    {|comma_left := RealizationAppN A U
    ; comma_right := RealizationSyntaxAppN A U
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation.
  intros Γ z. refine {|lower := _|}. reflexivity.
Qed.

(** Reuse the accepted product comparison to obtain application on the
    chosen product type index, not a newly chosen product object. *)

(** 复用已接收积比较，在选定积类型索引上得到应用，不另选积对象。 *)

Definition RealizationApplicationM (A U : Ty B)
  : @Hom G (O (ty_prod (ty_arr A U) A)) (O U)
  := RealizationGluingAppM A U ∘ RealizationGluingProductM (ty_arr A U) A.

(** ** Comparison with a Supplied Ambient Exponential

    An ambient exponential choice is an explicit input. Transposing the
    application square does not assert that its source is an exponential. *)

(** ** 与给定环境指数的比较

    环境指数选择是显式输入。转置应用方形，不断言其源对象为指数。 *)

Section AmbientComparison.
Context (HE : HasExponential gluing_products).
Local Existing Instance HE.

(** The actual arrow realization object maps into the ambient exponential. *)

(** 实际函数实现对象映到环境指数。 *)

Definition RealizationArrowComparisonM (A U : Ty B)
  : @Hom G (O (ty_arr A U)) (O U ^ O A)
  := ƛ (RealizationGluingAppM A U).

(** Evaluation of the comparison recovers precisely the original square. *)

(** 比较映射经求值恰好恢复原方形。 *)

Lemma realization_arrow_comparison_eval (A U : Ty B)
  : eval ∘ (RealizationArrowComparisonM A U × id) ≈ RealizationGluingAppM A U.
Proof. exact (exp_β (RealizationGluingAppM A U)). Qed.

(** This is the unique map into the supplied exponential with that
    evaluation equation; it is not an inverse or a closure theorem. *)

(** 它是到给定指数满足该求值方程的唯一映射；这不是逆或封闭性定理。 *)

Lemma realization_arrow_comparison_unique (A U : Ty B)
    (k : @Hom G (O (ty_arr A U)) (O U ^ O A))
    (H : eval ∘ (k × id) ≈ RealizationGluingAppM A U)
  : k ≈ RealizationArrowComparisonM A U.
Proof. apply exp_curry_unique. exact H. Qed.

(** The same evaluation law remains valid after any context substitution. *)

(** 任意上下文代入后仍满足同一求值律。 *)

Lemma realization_arrow_comparison_context (A U : Ty B)
    {Z : Ob G} (σ : Hom Z (O (ty_arr A U)))
  : eval ∘ ((RealizationArrowComparisonM A U ∘ σ) × id) ≈
      RealizationGluingAppM A U ∘ (σ × id).
Proof. change (@Cats.Cat.Exponential.Core.uncurry G gluing_products HE _ _ _
    (RealizationArrowComparisonM A U ∘ σ) ≈
      RealizationGluingAppM A U ∘ (σ × id)).
  rewrite exp_uncurry_comp_r. unfold RealizationArrowComparisonM.
  rewrite exp_β. reflexivity.
Qed.
End AmbientComparison.

End RealizationApplication.
