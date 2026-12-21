From Cats Require Export
  STLC.RealizationTerminalArrow.
From Cats Require Import
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  STLC.CategoricalGluing
  Cat.Exponential.Comparison
  Cat.Exponential.Transport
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

(** * Unit-Input Functions of the Original Relation Family

    Evaluate at unit and abstract a weakened related value. The intended
    inverse equations use specified equality, not equality of law fields. *)

(** * 原关系族的单位输入函数

    在单位处求值，并抽象弱化后的相关值。互逆方程使用指定相等，不比较定律字段。 *)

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

Section RealizationUnitInput.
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

(** Evaluation at the canonical unit syntax is natural. *)

(** 在规范单位语法处求值是自然的。 *)

Program Definition RealizationUnitInputSyntaxN (A : Ty B)
  : S (ty_arr ty_unit A) ⇒ S A
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func t := Lift (tm_app (lower t) tm_unit)|}|}
    {|nat_naturality := _|}.
Next Obligation. intros [t] [u] [h]. refine {|lower := _|}.
  apply tm_eq_app; [exact h | reflexivity]. Qed.
Next Obligation. intros [t]. refine {|lower := _|}. reflexivity. Qed.

(** Abstract a weakened syntax value, ignoring the added unit variable. *)

(** 抽象弱化的语法值，忽略新增单位变量。 *)

Program Definition RealizationUnitInputSyntaxInvN (A : Ty B)
  : S A ⇒ S (ty_arr ty_unit A)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func t := Lift (tm_lam (rename (lower t) ren_weaken))|}|}
    {|nat_naturality := _|}.
Next Obligation. intros [t] [u] [h]. refine {|lower := _|}.
  apply tm_eq_lam. apply tm_eq_rename. exact h. Qed.
Next Obligation. intros [t]. refine {|lower := _|}.
  apply tm_eq_lam. apply tm_eq_of_eq. symmetry. apply rename_weaken. Qed.

(** Use existing Kripke currying of the first projection, not a new
    implementation of coherent function values. *)

(** 使用首投影已有的 Kripke 柯里化，不重新实现相容函数值。 *)

Definition realization_unit_input_value (A : Ty B) (Γ : Ctx B) (v : SemF A Γ)
  : SemF (ty_arr ty_unit A) Γ
  := kripke_curry_at (SemF ty_unit) (SemF A) (SemF A)
      (PointwiseFstN (W^op) SetCat (SemF A) (SemF ty_unit)) Γ v.

(** Applying a realized unit-input function uses its stored witness. *)

(** 应用已实现的单位输入函数时，使用其所存见证。 *)

Program Definition RealizationUnitInputN (A : Ty B)
  : R (ty_arr ty_unit A) ⇒ R A
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
          ((Lift (tm_app (lower (fst z.1)) tm_unit),
            Lift (kripke_eval (SemF ty_unit) (SemF A) (lower (snd z.1)) tt)); _)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  destruct z as [[[t] [v]] h].
  exact (realizes_tm_eq A Γ _ _ _
    (tm_eq_app (tm_eq_of_eq (rename_id t)) (tm_eq_refl tm_unit))
    (h Γ idRen tm_unit tt tt)).
Defined.
Next Obligation.
  intros [[[t] [v]] h] [[[u] [w]] k] [[ht] [hv]].
  split; refine {|lower := _|}.
  - apply tm_eq_app; [exact ht | reflexivity].
  - apply kripke_eval_proper; [exact hv | exact tt].
Qed.
Next Obligation.
  intros [[[t] [v]] h]. split; refine {|lower := _|}.
  - reflexivity.
  - symmetry. exact (kripke_eval_reindex (SemF ty_unit) (SemF A) f v tt).
Qed.

(** Related constant functions retain the given value as computational
    input and transport its membership to each future world. *)

(** 相关常值函数保留给定值作为计算输入，并将其隶属运输到每个未来世界。 *)

Program Definition RealizationUnitInputInvN (A : Ty B)
  : R A ⇒ R (ty_arr ty_unit A)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
          ((Lift (tm_lam (rename (lower (fst z.1)) ren_weaken)),
            Lift (realization_unit_input_value A Γ (lower (snd z.1)))); _)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  destruct z as [[[t] [v]] h]. intros Δ ρ a w k.
  refine (realizes_tm_eq A Δ (rename t ρ) _ _ _
    (realizes_rename A Γ Δ ρ t v h)).
  symmetry. transitivity ((rename (rename t ren_weaken) (ren_lift ρ))[a/]).
  - apply tm_eq_function_β.
  - apply tm_eq_of_eq. rewrite rename_weaken.
    apply subst_weaken_single.
Defined.
Next Obligation.
  intros [[[t] [v]] h] [[[u] [w]] k] [[ht] [hv]].
  split; refine {|lower := _|}.
  - apply tm_eq_lam. apply tm_eq_rename. exact ht.
  - intros Δ ρ a. exact (func_proper (fmap (SemF A) ρ) v w hv).
Qed.
Next Obligation.
  intros [[[t] [v]] h]. split; refine {|lower := _|}.
  - apply tm_eq_lam. apply tm_eq_of_eq. symmetry. apply rename_weaken.
  - intros Δ ρ a. symmetry. exact (fmap_comp (IsFct := isFct (SemF A)) ρ f v).
Qed.

(** Abstraction followed by application cancels by beta. *)

(** 抽象后再应用，由 β 抵消。 *)

Lemma realization_unit_input_beta (A : Ty B) (Γ : Ctx B) (t : Tm Γ A)
  : TmEq@{b e _} (tm_app (tm_lam (rename t ren_weaken)) tm_unit) t.
Proof. transitivity ((rename t ren_weaken)[tm_unit/]).
  - apply tm_eq_function_β.
  - apply tm_eq_of_eq. apply subst_weaken_single.
Qed.

(** Unit eta replaces the fresh argument before function eta. *)

(** 单位 η 先替换新鲜实参，再使用函数 η。 *)

Lemma realization_unit_input_eta (A : Ty B) (Γ : Ctx B)
    (t : Tm Γ (ty_arr ty_unit A))
  : TmEq@{b e _} (tm_lam (rename (tm_app t tm_unit) ren_weaken)) t.
Proof.
  transitivity (tm_lam (tm_app (rename t ren_weaken) (tm_var var_zero))).
  - apply tm_eq_lam. apply tm_eq_app; [reflexivity |].
    symmetry. apply tm_eq_unit_η.
  - apply tm_eq_function_η.
Qed.

(** The syntax maps are inverse up to the original beta/eta equality. *)

(** 两个语法映射关于原 βη 相等互逆。 *)

Definition realization_unit_input_syntax_iso (A : Ty B)
  : S (ty_arr ty_unit A) ≅N S A.
Proof.
  exists (RealizationUnitInputSyntaxN A). intros Γ.
  exists (RealizationUnitInputSyntaxInvN A Γ). split; intros [t];
    refine {|lower := _|}.
  - apply realization_unit_input_eta.
  - apply realization_unit_input_beta.
Defined.

(** Naturality of the stored semantic function compares its future value
    with restriction of evaluation at unit. No law records are equated. *)

(** 所存语义函数的自然性将未来值与单位处求值的限制比较，不识别定律记录。 *)

Definition realization_unit_input_iso (A : Ty B)
  : R (ty_arr ty_unit A) ≅N R A.
Proof.
  exists (RealizationUnitInputN A). intros Γ.
  exists (RealizationUnitInputInvN A Γ). split.
  - intros [[[t] [v]] h]. split; refine {|lower := _|}.
    + apply realization_unit_input_eta.
    + intros Δ ρ a.
      transitivity (v Δ (idRen ∘Ren ρ) tt).
      * exact (kripke_naturality (hasKripkeApply := v) idRen ρ tt).
      * apply kripke_apply_proper; [apply ren_comp_id_l | exact tt].
  - intros [[[t] [v]] h]. split; refine {|lower := _|}.
    + apply realization_unit_input_beta.
    + exact (fmap_id (IsFct := isFct (SemF A)) v).
Defined.

(** Evaluation is a square on the original Gluing objects. *)

(** 求值给出原粘合对象上的方形。 *)

Program Definition RealizationUnitInputM (A : Ty B)
  : @Hom G (O (ty_arr ty_unit A)) (O A)
  :=
  {|CommaHom_commaSides :=
    {|comma_left := RealizationUnitInputN A
    ; comma_right := RealizationUnitInputSyntaxN A
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros Γ z. refine {|lower := _|}. reflexivity. Qed.

(** The comma criterion retains the two explicitly supplied inverse maps. *)

(** 逗号判据保留两个显式提供的逆映射。 *)

Definition realization_unit_input_is_iso (A : Ty B)
  : is_iso (RealizationUnitInputM A)
  := comma_is_iso (RealizationUnitInputM A)
      (nat_iso_is_iso (RealizationUnitInputN A) (realization_unit_input_iso A).2)
      (nat_iso_is_iso (RealizationUnitInputSyntaxN A) (realization_unit_input_syntax_iso A).2).

(** ** Transporting the Actual Evaluation

    Use the terminal-input projection property before transporting its
    representing object. No ambient exponential choice is required. *)

(** ** 运输实际求值

    先使用终输入投影性质，再运输表示对象，无须环境指数选择。 *)

(** Applying a constant function recovers the original related value. *)

(** 应用常值函数恢复原相关值。 *)

Lemma realization_unit_input_eval (A : Ty B)
  : RealizationGluingAppM ty_unit A ∘ ((realization_unit_input_is_iso A).1 × id) ≈ π1.
Proof.
  split.
  - intros Γ [[[[t] [v]] h] [[[a] [u]] k]].
    split; refine {|lower := _|}.
    + transitivity ((rename t ren_weaken)[a/]).
      * apply tm_eq_function_β.
      * apply tm_eq_of_eq. apply subst_weaken_single.
    + exact (fmap_id (IsFct := isFct (SemF A)) v).
  - intros Γ [[t] [a]]. refine {|lower := _|}.
    transitivity ((rename t ren_weaken)[a/]).
    + apply tm_eq_function_β.
    + apply tm_eq_of_eq. apply subst_weaken_single.
Qed.

(** The original arrow object represents exponentiation by the original
    unit object, using exactly the accepted application square. *)

(** 原函数对象表示以原单位对象为输入的指数，恰好使用已接收应用方形。 *)

Definition realization_unit_input_exp (A : Ty B)
  : @is_exp G gluing_products (O ty_unit) (O A) (O (ty_arr ty_unit A))
      (RealizationGluingAppM ty_unit A)
  := exp_apex_iso
      (terminal_argument_exp (realization_gluing_unit_terminal (B := B)) (O A))
      (iso_symm (RealizationUnitInputM A; realization_unit_input_is_iso A))
      (RealizationGluingAppM ty_unit A) (realization_unit_input_eval A).

(** ** The Specified Ambient Comparison

    Compare the new candidate property with a supplied ambient choice.
    Keep exactly the old arrow comparison and the candidate's transpose. *)

(** ** 指定的环境比较

    将新候选性质与给定环境选择比较，恰好保留原箭头比较及候选转置。 *)

Section AmbientUnitInput.
Context (HE : HasExponential gluing_products).
Local Existing Instance HE.
Let comparison (A : Ty B) : @Hom G (O (ty_arr ty_unit A)) (O A ^ O ty_unit)
  := RealizationArrowComparisonM HE ty_unit A.

(** General exponential uniqueness supplies the inverse without changing
    the accepted forward map or identifying universal-property records. *)

(** 一般指数唯一性提供逆，不改变已接收正向映射，也不识别泛性质记录。 *)

Definition realization_unit_input_comparison_iso (A : Ty B)
  : is_iso (comparison A)
  := (exp_unique (realization_unit_input_exp A)
      (@exp_universal G gluing_products HE (O ty_unit) (O A))).2.
End AmbientUnitInput.

End RealizationUnitInput.
