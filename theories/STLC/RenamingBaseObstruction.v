From Cats Require Export
  STLC.RealizationUnitInput.
From Cats Require Import
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  STLC.CategoricalGluing
  Cat.Exponential.Product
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

(** * A Renaming-Natural Base Consumer

    Probe the actual strength of the renaming presheaf interface. A
    shape-dependent operation need not have substitution naturality.
    The accepted normalizer is used to define the operation, not to claim
    a new categorical normalization proof. *)

(** * 重命名自然的基类型消费者

    检验重命名预层接口的实际强度。依赖形状的运算未必关于代换自然。
    使用已接收正规化器定义运算，不据此声称新的范畴正规化证明。 *)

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

Section RenamingBaseProbe.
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

Context (label : B).
Let Base := ty_base label.

(** The variable-head observation is preserved by every renaming. *)

(** 每个重命名都保持变量头观察。 *)

Definition normal_var_head {Γ : Ctx B} {A : Ty B} (v : Nf Γ A) : bool
  := match v with
     | nf_base (ne_var _) => true
     | _ => false
     end.

(** This observation depends on constructors, not variable names. *)

(** 此观察依赖构造子，而非变量名称。 *)

Lemma normal_var_head_rename {Γ Δ : Ctx B} {A : Ty B}
    (v : Nf Γ A) (ρ : Ren Δ Γ)
  : normal_var_head (rename_nf v ρ) = normal_var_head v.
Proof. destruct v; cbn; try reflexivity. destruct n; reflexivity. Qed.

(** ** An Explicit Respectful Observation

    The abstract consumer needs only a Boolean observation respecting
    beta/eta equality and renaming. Its data is passed once, so different
    implicit normalizer instances cannot enter the two branches. *)

(** ** 显式保相等观察

    抽象消费者只需要保持 βη 相等与重命名的布尔观察。显式传入同一数据，
    因而两个分支不会使用不同的隐式正规化器实例。 *)

Section AbstractProbe.
Context (head : ∀ Γ : Ctx B, Tm Γ Base → bool).
Context (head_proper : ∀ (Γ : Ctx B) (t u : Tm Γ Base),
    TmEq@{b e _} t u → head Γ t = head Γ u).
Context (head_rename : ∀ (Γ Δ : Ctx B) (t : Tm Γ Base) (ρ : Ren Δ Γ),
    head Δ (rename t ρ) = head Γ t).

(** Apply at a variable head; otherwise return the supplied argument. *)

(** 变量头处作应用，否则返回给定实参。 *)

Definition base_probe_tm {Γ : Ctx B} (f : Tm Γ (ty_arr Base Base)) (a : Tm Γ Base)
  : Tm Γ Base
  := if head _ a then tm_app f a else a.

(** Both branches respect the old term equality. *)

(** 两个分支都保持已有项相等。 *)

Program Definition BaseProbeSyntaxN
  : PointwiseProductF (S (ty_arr Base Base)) (S Base) ⇒ S Base
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z := Lift (base_probe_tm (lower (fst z)) (lower (snd z)))|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros [[f] [a]] [[g] [c]] [[hf] [ha]]. refine {|lower := _|}.
  unfold base_probe_tm. cbn [fst snd lower] in *. rewrite (head_proper _ _ _ ha).
  destruct (head _ c); [apply tm_eq_app |]; assumption.
Qed.
Next Obligation.
  intros [[f0] [a]]. refine {|lower := _|}. apply tm_eq_of_eq.
  unfold base_probe_tm. cbn [fst snd lower]. rewrite head_rename.
  destruct (head _ a); reflexivity.
Qed.

(** Lift the syntax consumer through the already accepted open evaluation
    lift. Membership remains Type valued in the output carrier. *)

(** 通过已接收开放求值提升来提升语法消费者，输出载体中的隶属仍取值于 Type。 *)

Program Definition BaseProbeM
  : @Hom G (O (ty_arr Base Base) × O Base) (O Base)
  :=
  {|CommaHom_commaSides :=
    {|comma_left := OpenEvaluationGlueN Base ∘Nv
       (BaseProbeSyntaxN ∘Nv PointwiseProductN
         (comma_arrow (O (ty_arr Base Base))) (comma_arrow (O Base)))
    ; comma_right := BaseProbeSyntaxN
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros Γ z. refine {|lower := _|}. reflexivity. Qed.

(** ** Failure of a Syntactic Transpose

    Variable and blocked-application observations distinguish renaming
    from substitution. These two properties suffice for the obstruction. *)

(** ** 语法转置不存在

    变量与被阻塞应用的观察区分重命名和代换，这两个性质足以给出障碍。 *)

Context (head_var : ∀ (Γ : Ctx B) (x : Var Γ Base), head Γ (tm_var x) = true).
Context (head_app : ∀ (Γ : Ctx B) (f : Var Γ (ty_arr Base Base)) (x : Var Γ Base),
    head Γ (tm_app (tm_var f) (tm_var x)) = false).

Local Lemma probe_var (Γ : Ctx B) (f : Tm Γ (ty_arr Base Base)) (x : Var Γ Base)
  : base_probe_tm f (tm_var x) = tm_app f (tm_var x).
Proof. unfold base_probe_tm. rewrite head_var. reflexivity. Qed.

Local Lemma probe_app (Γ : Ctx B) (f : Tm Γ (ty_arr Base Base))
    (g : Var Γ (ty_arr Base Base)) (x : Var Γ Base)
  : base_probe_tm f (tm_app (tm_var g) (tm_var x)) = tm_app (tm_var g) (tm_var x).
Proof. unfold base_probe_tm. rewrite head_app. reflexivity. Qed.

Local Lemma repeated_application_distinct {Γ : Ctx B}
    (f : Var Γ (ty_arr Base Base)) (x : Var Γ Base)
    (h : TmEq@{b e _} (tm_app (tm_var f) (tm_app (tm_var f) (tm_var x)))
      (tm_app (tm_var f) (tm_var x))) : False.
Proof.
  pose proof (nf_tm_eq h) as H.
  pose (nx := nf_base (ne_var x)).
  pose (nfx := nf_base (ne_app (ne_var f) nx)).
  pose (nffx := nf_base (ne_app (ne_var f) nfx)).
  change (nf (embed_nf nffx) = nf (embed_nf nfx)) in H.
  rewrite !nf_embed_nf in H. unfold nffx, nfx, nx in H. discriminate.
Qed.

Let Γf : Ctx B := ctx_snoc ctx_empty (ty_arr Base Base).
Let Γx : Ctx B := ctx_snoc Γf Base.
Let f0 : Var Γf (ty_arr Base Base) := var_zero.
Let fx : Var Γx (ty_arr Base Base) := inl f0.
Let xx : Var Γx Base := var_zero.
Let ft : Tm Γx (ty_arr Base Base) := tm_var fx.
Let xt : Tm Γx Base := tm_var xx.
Let σ : Sub Γx Γx
  := sub_extend (RenSub (@ren_weaken B Γf Base)) (tm_app ft xt).

Local Lemma probe_subst_weaken (t : Tm Γf (ty_arr Base Base))
  : subst (rename t (@ren_weaken B Γf Base)) σ = rename t (@ren_weaken B Γf Base).
Proof. rewrite subst_rename. change (t[RenSub (@ren_weaken B Γf Base)] = rename t (@ren_weaken B Γf Base)).
  apply subst_ren.
Qed.

(** A natural map on function syntax cannot implement this consumer.
    Naturality fixes its value on a fresh argument extension; substituting
    a blocked application then contradicts the two head observations. *)

(** 函数语法上的自然映射不能实现此消费者。自然性固定其在新鲜实参扩充处
    的值，代入被阻塞应用后便与两个头部观察矛盾。 *)

Lemma base_probe_no_syntax_transpose (k : S (ty_arr Base Base) ⇒ S (ty_arr Base Base))
    (H : (RealizationSyntaxAppN Base Base ∘Nv PointwiseProductN k IdN) ≈N BaseProbeSyntaxN)
  : False.
Proof.
  pose (t := lower (k Γf {|lower := tm_var f0|})).
  pose (v := lower (k Γx {|lower := ft|})).
  pose proof (lower (nat_naturality k (@ren_weaken B Γf Base) {|lower := tm_var f0|})) as K.
  change (TmEq@{b e _} v (rename t (@ren_weaken B Γf Base))) in K.
  pose proof (lower (H Γx ({|lower := ft|}, {|lower := xt|}))) as Hx.
  change (TmEq@{b e _} (tm_app v xt) (base_probe_tm ft xt)) in Hx.
  unfold xt in Hx. rewrite probe_var in Hx.
  pose proof (lower (H Γx ({|lower := ft|}, {|lower := tm_app ft xt|}))) as Ha.
  change (TmEq@{b e _} (tm_app v (tm_app ft xt)) (base_probe_tm ft (tm_app ft xt))) in Ha.
  unfold ft, xt in Ha. rewrite probe_app in Ha.
  assert (L : TmEq@{b e _} (tm_app (rename t (@ren_weaken B Γf Base)) xt) (tm_app ft xt)).
  { transitivity (tm_app v xt).
    - apply tm_eq_app; [symmetry; exact K | reflexivity].
    - exact Hx. }
  assert (Ra : TmEq@{b e _} (tm_app (rename t (@ren_weaken B Γf Base)) (tm_app ft xt)) (tm_app ft xt)).
  { transitivity (tm_app v (tm_app ft xt)).
    - apply tm_eq_app; [symmetry; exact K | reflexivity].
    - exact Ha. }
  pose proof (tm_eq_subst L Γx σ) as HS.
  change (TmEq@{b e _} (tm_app (subst (rename t (@ren_weaken B Γf Base)) σ) (tm_app ft xt))
    (tm_app ft (tm_app ft xt))) in HS.
  rewrite probe_subst_weaken in HS.
  exact (repeated_application_distinct fx xx (tm_eq_trans (tm_eq_sym HS) Ra)).
Qed.

(** Consequently the specified original evaluation cannot satisfy the
    exponential property. This is a map from its Type-valued candidate
    witness to False, not a Prop truncation of the interface. *)

(** 因而指定原求值不满足指数性质。这里将其 Type 值候选见证映到 False，
    不把接口截断到 Prop。 *)

Lemma base_probe_not_exp
    (HE : @is_exp G gluing_products (O Base) (O Base) (O (ty_arr Base Base))
      (RealizationGluingAppM Base Base)) : False.
Proof.
  destruct (HE (O (ty_arr Base Base)) BaseProbeM) as [k Hk].
  apply (base_probe_no_syntax_transpose (comma_right k)).
  exact (snd (this Hk)).
Qed.

End AbstractProbe.

(** ** The Accepted Normalization Instance

    Fix the actual normalizer operation once. Its old respectfulness,
    renaming theorem and retraction supply all required observations. *)

(** ** 已接收的正规化实例

    固定一次实际正规化运算，使用已有保相等性、重命名定理与回缩提供所需观察。 *)

Let actual_head (Γ : Ctx B) (t : Tm Γ Base) : bool := normal_var_head (nf t).

Local Lemma actual_head_proper (Γ : Ctx B) (t u : Tm Γ Base)
    (h : TmEq@{b e _} t u) : actual_head Γ t = actual_head Γ u.
Proof. unfold actual_head. rewrite (nf_tm_eq h). reflexivity. Qed.

Local Lemma actual_head_rename (Γ Δ : Ctx B) (t : Tm Γ Base) (ρ : Ren Δ Γ)
  : actual_head Δ (rename t ρ) = actual_head Γ t.
Proof. unfold actual_head. rewrite nf_rename. apply normal_var_head_rename. Qed.

Local Lemma actual_head_var (Γ : Ctx B) (x : Var Γ Base)
  : actual_head Γ (tm_var x) = true.
Proof.
  unfold actual_head.
  change (normal_var_head (nf (embed_nf (nf_base (ne_var x)))) = true).
  rewrite nf_embed_nf. reflexivity.
Qed.

Local Lemma actual_head_app (Γ : Ctx B) (f : Var Γ (ty_arr Base Base)) (x : Var Γ Base)
  : actual_head Γ (tm_app (tm_var f) (tm_var x)) = false.
Proof.
  unfold actual_head.
  change (normal_var_head (nf (embed_nf (nf_base (ne_app (ne_var f) (nf_base (ne_var x)))))) = false).
  rewrite nf_embed_nf. reflexivity.
Qed.

(** This is an actual morphism of the original Gluing, not just a raw
    operation on syntax trees. No new default or assumption is introduced. *)

(** 这是原粘合中的实际态射，不只是语法树上的原始运算；不引入默认或假设。 *)

Definition NormalizedBaseProbeM
  : @Hom G (O (ty_arr Base Base) × O Base) (O Base)
  := BaseProbeM actual_head actual_head_proper actual_head_rename.

(** The concrete consumer has no mediator even before uniqueness is
    considered. Its base naturality alone already gives the contradiction. *)

(** 尚未考虑唯一性时，此具体消费者就不存在中介；仅其基自然性已导致矛盾。 *)

Lemma normalization_base_no_transpose
    (k : @Hom G (O (ty_arr Base Base)) (O (ty_arr Base Base)))
    (H : @HomEq G ((O (ty_arr Base Base) × O Base)%ob) (O Base)
      (RealizationGluingAppM Base Base ∘ (k × id)) NormalizedBaseProbeM) : False.
Proof.
  apply (base_probe_no_syntax_transpose actual_head actual_head_proper actual_head_rename
    actual_head_var actual_head_app (comma_right k)).
  exact (snd H).
Qed.

(** The concrete original evaluation has no exponential property at this
    base arrow. The previous unit and product results are unaffected. *)

(** 此基类型箭头处的具体原求值不具有指数性质；此前单位与积结果不受影响。 *)

Lemma normalization_base_not_exp
    (HE : @is_exp G gluing_products (O Base) (O Base) (O (ty_arr Base Base))
      (RealizationGluingAppM Base Base)) : False.
Proof. exact (base_probe_not_exp actual_head actual_head_proper actual_head_rename
  actual_head_var actual_head_app HE). Qed.

(** ** Comparison with Supplied Ambient Exponentials

    The full ambient Gluing may still be cartesian closed. Its original
    comparison is not invertible for this specified relation arrow. *)

(** ** 与给定环境指数比较

    完整环境粘合仍可笛卡尔闭，但其原比较对这个指定关系函数对象不可逆。 *)

Section AmbientComparison.
Context (HE : HasExponential gluing_products).
Local Existing Instance HE.
Let comparison : @Hom G (O (ty_arr Base Base)) (O Base ^ O Base)
  := RealizationArrowComparisonM HE Base Base.

(** An inverse would transport the ambient exponential property back to
    the original application, contradicting the concrete consumer. *)

(** 若有逆，就能将环境指数性质运输回原应用，与具体消费者矛盾。 *)

Lemma normalization_base_comparison_not_iso (Hi : is_iso comparison) : False.
Proof.
  apply normalization_base_not_exp.
  refine (exp_apex_iso (@exp_universal G gluing_products HE (O Base) (O Base))
    (iso_symm (comparison; Hi)) (RealizationGluingAppM Base Base) _).
  change (RealizationGluingAppM Base Base ∘ (Hi.1 × id) ≈ eval).
  assert (Hβ : @HomEq G ((O (ty_arr Base Base) × O Base)%ob) (O Base)
    (eval ∘ (comparison × id)) (RealizationGluingAppM Base Base)).
  { exact (realization_arrow_comparison_eval HE Base Base). }
  rewrite <- Hβ.
  transitivity (eval ∘ ((comparison × id) ∘ (Hi.1 × id))).
  - exact (comp_assoc eval (comparison × id) (Hi.1 × id)).
  - transitivity (eval ∘ ((comparison ∘ Hi.1) × (id ∘ id))).
    + apply comp_proper; [reflexivity |]. symmetry. apply cross_comp.
    + transitivity (eval[O Base,O Base] ∘ id[((O Base ^ O Base) × O Base)%ob]).
      * apply comp_proper; [reflexivity |]. transitivity ((id[(O Base ^ O Base)%ob] × id[O Base])%hom).
        -- apply cross_proper; [exact (snd Hi.2) | apply comp_id_l].
        -- apply cross_id.
      * apply comp_id_r.
Qed.
End AmbientComparison.

End RenamingBaseProbe.
