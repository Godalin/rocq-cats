From Cats Require Export
  STLC.RealizationApplication.
From Cats Require Import
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  STLC.CategoricalGluing
  Cat.Exponential.Terminal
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

(** * Unit-Codomain Arrows of the Original Relation Family

    This special case is exponentially closed without asserting closure
    for arbitrary codomains. Stored relation evidence is not identified. *)

(** * 原关系族的单位余域函数

    此特例具有指数封闭性，不断言任意余域的封闭性，也不识别已存关系证据。 *)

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

Section RealizationTerminalArrow.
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

(** Every syntactic function into unit equals the constant unit function. *)

(** 每个到单位的语法函数都等于常值单位函数。 *)

Lemma realization_unit_arrow_syntax (A : Ty B) (Γ : Ctx B)
    (t : Tm Γ (ty_arr A ty_unit))
  : TmEq@{b e _} t (tm_lam tm_unit).
Proof.
  transitivity (tm_lam (tm_app (rename t ren_weaken) (tm_var var_zero))).
  - symmetry. apply tm_eq_function_η.
  - apply tm_eq_lam. apply tm_eq_unit_η.
Qed.

(** The constant semantic function stores only unit observations. *)

(** 常值语义函数只保存单位观察。 *)

Program Definition realization_unit_function (A : Ty B) (Γ : Ctx B)
  : SemF (ty_arr A ty_unit) Γ
  := MakeKripkeFunction
    {|kripke_apply Δ ρ a := tt|}
    {|kripke_apply_proper := _; kripke_naturality := _|}.
Next Obligation. intros ρ τ h a c k. exact tt. Qed.
Next Obligation. exact tt. Qed.

(** A canonical related pair retains a Type-valued arrow witness. *)

(** 规范相关配对保留 Type 值的函数见证。 *)

Program Definition RealizationUnitArrowN (A : Ty B)
  : ConstF (W^op) UnitS ⇒ R (ty_arr A ty_unit)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func _ :=
          ((Lift (tm_lam tm_unit), Lift (realization_unit_function A Γ));
            λ Δ ρ a v h, tt)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros x y h. split; refine {|lower := _|}.
  - reflexivity.
  - intros Δ ρ a. exact tt.
Qed.
Next Obligation.
  intros x. split; refine {|lower := _|}.
  - reflexivity.
  - intros Δ ρ a. exact tt.
Qed.

(** The canonical pair lies over the canonical unit-valued function. *)

(** 规范配对位于规范单位值函数之上。 *)

Program Definition RealizationUnitArrowM (A : Ty B)
  : @Hom G (@Term G gluing_terminal) (O (ty_arr A ty_unit))
  :=
  {|CommaHom_commaSides :=
    {|comma_left := RealizationUnitArrowN A
    ; comma_right := MakeNat
      {|nt Γ := MakeFunS_resp {|resp_func _ := Lift (tm_lam tm_unit)|}|}
      {|nat_naturality := _|}
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros x y h. refine {|lower := _|}. reflexivity. Qed.
Next Obligation. intros x. refine {|lower := _|}. reflexivity. Qed.
Next Obligation. intros Γ x. refine {|lower := _|}. reflexivity. Qed.

(** Every square into the unit-valued function object is unique. Equality
    observes syntax and semantic values, never membership witnesses. *)

(** 到单位值函数对象的每个方形都唯一。相等观察语法与语义值，不比较隶属见证。 *)

Definition realization_unit_arrow_terminal (A : Ty B)
  : @is_terminal G (O (ty_arr A ty_unit)).
Proof.
  intros Z. exists (RealizationUnitArrowM A ∘ !). split; [exact I |].
  intros k _. split.
  - intros Γ z. destruct (comma_left k Γ z) as [[[t] [v]] h].
    split; refine {|lower := _|}.
    + apply realization_unit_arrow_syntax.
    + intros Δ ρ a. exact tt.
  - intros Γ z. refine {|lower := _|}. apply realization_unit_arrow_syntax.
Defined.

(** The actual application square is an exponential for unit codomain,
    without any chosen ambient exponential or pullback assumption. *)

(** 实际应用方形是单位余域的指数，无须选定环境指数或拉回假设。 *)

Definition realization_unit_arrow_exp (A : Ty B)
  : @is_exp G gluing_products (O A) (O ty_unit) (O (ty_arr A ty_unit))
      (RealizationGluingAppM A ty_unit)
  := terminal_exp (realization_gluing_unit_terminal (B := B))
      (RealizationGluingAppM A ty_unit) (realization_unit_arrow_terminal A).

(** ** The Already Specified Ambient Comparison

    If ambient exponentials are supplied, keep the accepted comparison
    itself as the forward map. Terminality supplies its explicit inverse. *)

(** ** 已指定的环境比较

    若给定环境指数，保留已接收的比较本身作为正向映射，由终性提供显式逆。 *)

Section AmbientUnitComparison.
Context (HE : HasExponential gluing_products).
Local Existing Instance HE.
Let comparison (A : Ty B) : @Hom G (O (ty_arr A ty_unit)) (O ty_unit ^ O A)
  := RealizationArrowComparisonM HE A ty_unit.

(** The inverse is the stored terminal mediator, not a new choice. *)

(** 逆为所存终中介，不是另一项选择。 *)

Definition realization_unit_arrow_comparison_iso (A : Ty B)
  : is_iso (comparison A).
Proof.
  exists (realization_unit_arrow_terminal A (O ty_unit ^ O A)%ob).1.
  split.
  - apply term_id. exact (realization_unit_arrow_terminal A).
  - apply term_id.
    exact (exp_terminal_source (realization_gluing_unit_terminal (B := B))
      eval (@exp_universal G gluing_products HE (O A) (O ty_unit))).
Defined.
End AmbientUnitComparison.

End RealizationTerminalArrow.
