From Cats Require Export
  STLC.Semantics
  STLC.Types.Category.
From Cats Require Import
  Cat.Induced
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Exponential.Core
  Cat.CCC.Core
  Cat.Functor.Core
  Cat.CCC.Functor.

(** * Context Interpretation and Semantic Substitution *)

(** * 上下文解释与语义替换 *)

(** ** Why interpreting substitutions needs a tuple map

    An interpreted context is a nested product. [env_tuple] turns one arrow
    for each variable into an arrow to that product. Its beta law recovers
    each component; its eta law reconstructs a map from those components.
    These laws justify treating environments and context arrows as two
    presentations of the same semantic data up to specified equality.

    [sub_interp] tuples the interpretations of all terms assigned by a
    substitution. The term substitution theorem becomes precomposition
    with this arrow. Identity and composition then follow from the raw
    substitution algebra and tuple laws. A further soundness argument
    shows that beta/eta equal assignments have equal denotations, which is
    the respectfulness required to assemble [InterpretF] on the syntactic
    hom-setoids. Its arrow map is concrete data, not a choice from a
    Prop-only existence statement. *)

(** ** 为什么解释替换需要元组映射

    上下文的解释是嵌套积。[env_tuple] 把每个变量的一条箭头组成指向该积的
    箭头。β 律恢复各分量，η 律由这些分量重建映射。因此，环境与上下文箭头
    是同一语义数据的两种表示，并按指定相等联系。

    [sub_interp] 将替换所赋各项的解释组成元组，项替换定理就变成沿该箭头
    预合成。单位与复合随后由原始替换代数及元组定律推出。另用可靠性证明
    βη 相等赋值具有相等解释，得到组装 [InterpretF] 时所需的 Hom 广集
    保相等性。其箭头映射是具体数据，不是从 Prop 层存在性中进行选择。 *)

Local Open Scope hom_scope.
Local Open Scope cat_scope.

(** ** Interpreting Context Substitutions

    Fix a CCC [C] and a base-type assignment [I]. Interpret tuples and
    substitutions as arrows, prove substitution compatibility, and assemble
    the interpretation functor. *)

(** ** 解释上下文替换

    固定 CCC [C] 及基类型赋值 [I]，将元组和替换解释为箭头，证明替换相容性，并组装解释函子。 *)

Section Interpretation.
Universes b e l.
Context {B : Type@{b}} {C : CCC} (I : B → @Ob C).

(** Assemble variable assignments into their representing context product. *)

(** 将变量赋值组装为其表示上下文积中的态射。 *)

Fixpoint env_tuple {X Γ} (ρ : Env I X Γ)
  : Hom X (CtxI I Γ)
  := match Γ as Γ return Env I X Γ → Hom X (CtxI I Γ) with
  | ctx_empty => λ _, !
  | ctx_snoc Γ A => λ ρ,
      ⟨env_tuple (λ U x, ρ U (var_succ x)), ρ A var_zero⟩
  end ρ.

(** Pointwise equal environments give equal tuples. *)

(** 逐点相等的环境给出相等的元组。 *)

Lemma env_tuple_ext {X Γ} (ρ τ : Env I X Γ) (H : EnvEq I ρ τ)
  : env_tuple ρ ≈ env_tuple τ.
Proof.
  induction Γ; cbn; [reflexivity |].
  apply product_pair_proper; [apply IHΓ | apply H].
  intros U x. apply H.
Qed.

(** The projections recover every assigned variable. *)

(** 投影恢复每个变量的赋值。 *)

Lemma env_tuple_β {X Γ} (ρ : Env I X Γ)
  : EnvEq I (env_comp I (ctx_env I Γ) (env_tuple ρ)) ρ.
Proof.
  induction Γ; intros U x; [destruct x |].
  destruct x as [x | x]; cbn [env_comp ctx_env env_lift env_extend].
  - unfold env_lift, env_extend, env_comp; cbn.
    rewrite comp_assoc, product_β1. apply IHΓ.
  - destruct x. unfold env_lift, env_extend, env_comp; cbn.
    apply product_β2.
Qed.

(** A map into a context is recovered from all its projections. *)

(** 指向上下文的态射由其全部投影恢复。 *)

Lemma env_tuple_η {X Γ} (f : Hom X (CtxI I Γ))
  : env_tuple (env_comp I (ctx_env I Γ) f) ≈ f.
Proof.
  induction Γ; cbn [env_tuple ctx_env env_comp env_lift env_extend].
  - symmetry. apply term_η.
  - transitivity (⟨π1 ∘ f, π2 ∘ f⟩).
    + apply product_pair_proper; [|reflexivity].
      transitivity (env_tuple (env_comp I (ctx_env I Γ) (π1 ∘ f))).
      * apply env_tuple_ext. intros U x. apply comp_assoc.
      * apply IHΓ.
    + symmetry. apply product_η.
Qed.

(** Tupling commutes with precomposition. *)

(** 元组与预合成交换。 *)

Lemma env_tuple_comp {X Y Γ} (ρ : Env I X Γ) (f : Hom Y X)
  : env_tuple (env_comp I ρ f) ≈ env_tuple ρ ∘ f.
Proof.
  induction Γ; cbn [env_tuple env_comp].
  - symmetry. apply term_comp_l.
  - etransitivity.
    + apply product_pair_proper; [apply IHΓ | reflexivity].
    + symmetry. apply product_comp_r.
Qed.

(** Interpret simultaneous substitution by tupling its interpreted terms. *)

(** 将替换所赋项的解释组成元组，得到同时替换的解释。 *)

Definition sub_interp {Γ Δ} (σ : Sub Δ Γ)
  : Hom (CtxI I Δ) (CtxI I Γ)
  := env_tuple (λ U x, tm_interp I (σ U x)).

(** A syntactic substitution becomes categorical precomposition. *)

(** 语法替换成为范畴中的预合成。 *)

Theorem tm_interp_subst {Γ A} (t : Tm Γ A) {Δ} (σ : Sub Δ Γ)
  : tm_interp I (subst t σ) ≈ tm_interp I t ∘ sub_interp σ.
Proof.
  unfold tm_interp. rewrite tm_eval_subst.
  transitivity (tm_eval I t
    (env_comp I (ctx_env I Γ) (sub_interp σ))).
  - apply tm_eval_ext. intros U x. symmetry.
    exact (env_tuple_β (λ V y, tm_interp I (σ V y)) U x).
  - apply tm_eval_comp.
Qed.

(** Pointwise beta/eta equal substitutions have equal denotations. *)

(** 逐点 βη 相等的替换具有相等解释。 *)

Lemma sub_interp_proper {Γ Δ} {σ τ : Sub Δ Γ} (H : SubTmEq@{b e _} σ τ)
  : sub_interp σ ≈ sub_interp τ.
Proof. apply env_tuple_ext. intros U x. apply tm_interp_sound. apply H. Qed.

(** The identity substitution denotes the identity morphism. *)

(** 恒等替换解释为恒等态射。 *)

Lemma sub_interp_id {Γ}
  : sub_interp (@sub_id B Γ) ≈ id.
Proof.
  transitivity (env_tuple (env_comp I (ctx_env I Γ) id)).
  - apply env_tuple_ext. intros U x. symmetry. apply comp_id_r.
  - apply env_tuple_η.
Qed.

(** Substitution composition denotes morphism composition. *)

(** 替换复合解释为态射复合。 *)

Lemma sub_interp_comp {Γ Δ Θ} (σ : Sub Δ Γ) (τ : Sub Θ Δ)
  : sub_interp (sub_comp σ τ) ≈ sub_interp σ ∘ sub_interp τ.
Proof.
  transitivity (env_tuple (env_comp I
    (λ U x, tm_interp I (σ U x)) (sub_interp τ))).
  - apply env_tuple_ext. intros U x. apply tm_interp_subst.
  - apply env_tuple_comp.
Qed.

(** The semantic substitution laws assemble the interpretation functor. *)

(** 语义替换定律组装为解释函子。 *)

Program Definition InterpretF
  : Fct (CtxCat@{b e l} B) C
  := MakeFct
    {|fobj := CtxI I
    ; fmap Γ Δ σ := sub_interp σ
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros σ τ H. apply sub_interp_proper. exact H. Qed.
Next Obligation. apply sub_interp_id. Qed.
Next Obligation. apply sub_interp_comp. Qed.

End Interpretation.

(** * Interpreting the Type Presentation *)

(** * 类型呈现的解释 *)

(** ** Removing an irrelevant terminal factor

    Recursive context interpretation sends a singleton context to a product
    of the terminal object with its variable type. For the type presentation
    we instead evaluate its single-variable component using [single_env],
    whose variable assignment is the identity on [TyI I A]. The arrow map
    [type_interp] therefore has source [TyI I A] directly.

    Substitution compatibility proves the functor laws, and equational
    soundness proves respectfulness. The chosen literal unit, product and
    function objects interpret as the corresponding target constructions.
    Preservation is nevertheless stated through the standard canonical
    comparisons of [IsCCCF]. This supplies the common interface used for
    arbitrary structure-preserving functors, without identifying records
    or all their chosen objects by native equality. *)

(** ** 消除无关的终对象因子

    递归上下文解释把单变量上下文送到终对象与变量类型的积。类型呈现则使用
    [single_env] 求值其单变量分量，变量赋值为 [TyI I A] 上的恒等箭头。
    因此，箭头映射 [type_interp] 直接以 [TyI I A] 为源。

    替换相容性证明函子律，等式可靠性证明保相等性。所选的字面单位、积和函数
    对象解释为目标的相应构造；保持性仍通过 [IsCCCF] 的标准规范比较陈述。
    这给任意保持结构函子提供统一接口，无须把记录或其全部选定对象判为原生
    相等。 *)

(** ** Interpreting the Type Category

    Fix a CCC [C] and base-type assignment [I]. Interpret arrows between types
    using singleton environments and assemble the functor together with
    terminal and product preservation. *)

(** ** 解释类型范畴

    固定 CCC [C] 及基类型赋值 [I]，用单变量环境解释类型间箭头，组装解释函子，并给出终对象及积的保持性。 *)

Section TypeInterpretation.
Universes b e l.
Context {B : Type@{b}} {C : CCC} (I : B → @Ob C).

(** The single input variable denotes the identity, without a terminal factor. *)

(** 单个输入变量表示恒等态射，不带额外终对象因子。 *)

Definition single_env (A : Ty B)
  : Env I (TyI I A) (ctx_snoc ctx_empty A)
  := λ U x, match x with
  | inl x => match x with end
  | inr x => match x in NewVar _ V return Hom (TyI I A) (TyI I V) with
    | new_var => id
    end
  end.

(** Evaluate a singleton substitution directly on its input object. *)

(** 在输入对象上直接求值单变量替换。 *)

Definition type_interp {A U}
    (h : (@Hom (TyCat@{b e l} B)) A U)
  : Hom (TyI I A) (TyI I U)
  := tm_eval I (h U var_zero) (single_env A).

(** Singleton composition is semantic precomposition. *)

(** 单变量复合解释为语义预合成。 *)

Lemma type_interp_comp {A U V}
    (g : (@Hom (TyCat@{b e l} B)) U V)
    (f : (@Hom (TyCat@{b e l} B)) A U)
  : type_interp (g ∘ f) ≈ type_interp g ∘ type_interp f.
Proof.
  change (tm_eval I ((g V var_zero)[f]) (single_env A) ≈
    tm_eval I (g V var_zero) (single_env U) ∘
      tm_eval I (f U var_zero) (single_env A)).
  rewrite tm_eval_subst.
  transitivity (tm_eval I (g V var_zero)
    (env_comp I (single_env U)
      (tm_eval I (f U var_zero) (single_env A)))).
  - apply tm_eval_ext. intros W [x | x]; [destruct x | destruct x].
    cbn [single_env env_comp]. symmetry. apply comp_id_l.
  - apply tm_eval_comp.
Qed.

(** The semantic functor on literal type objects. *)

(** 字面类型对象上的语义函子。 *)

Program Definition TypeInterpretF
  : Fct (TyCat@{b e l} B) C
  := MakeFct
    {|fobj := TyI I
    ; fmap A U h := type_interp h
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros f g H. apply tm_eval_sound. exact (H _ var_zero).
Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. exact (type_interp_comp f g). Qed.

(** Interpretation preserves the first literal projection. *)

(** 解释保持第一个字面投影。 *)

Lemma type_interp_π1 (X Y : Ty B)
  : fmap TypeInterpretF (@Cats.Cat.Product.Core.π1
      (TyCat@{b e l} B) (TyCat_HasProduct B) X Y) ≈
      π1 (C := C) (X := TyI I X) (Y := TyI I Y).
Proof. exact (@comp_id_r C _ _ (π1 (X := TyI I X) (Y := TyI I Y))). Qed.

(** Interpretation preserves the second literal projection. *)

(** 解释保持第二个字面投影。 *)

Lemma type_interp_π2 (X Y : Ty B)
  : fmap TypeInterpretF (@Cats.Cat.Product.Core.π2
      (TyCat@{b e l} B) (TyCat_HasProduct B) X Y) ≈
      π2 (C := C) (X := TyI I X) (Y := TyI I Y).
Proof. exact (@comp_id_r C _ _ (π2 (X := TyI I X) (Y := TyI I Y))). Qed.

(** Literal evaluation denotes the selected target evaluation. *)

(** 字面求值解释为目标选定求值。 *)

Lemma type_interp_eval (X Y : Ty B)
  : fmap TypeInterpretF (@Cats.Cat.Exponential.Core.eval
      (TyCat@{b e l} B) (TyCat_HasProduct B)
      (TyCat_HasExponential B) X Y) ≈
      @Cats.Cat.Exponential.Core.eval C (CartCat_hasProduct C)
        (CCC_hasExponential C) (TyI I X) (TyI I Y).
Proof.
  change (app
    (π1 (C := C) (X := (TyI I Y ^ TyI I X)%ob) (Y := TyI I X) ∘ id)
    (π2 ∘ id) ≈ @Cats.Cat.Exponential.Core.eval C
      (CartCat_hasProduct C)
        (CCC_hasExponential C) (TyI I X) (TyI I Y)).
  rewrite !(@comp_id_r C). unfold app.
  transitivity (@Cats.Cat.Exponential.Core.eval C
    (CartCat_hasProduct C)
      (CCC_hasExponential C) (TyI I X) (TyI I Y) ∘ id).
  - apply comp_proper; [reflexivity |].
    symmetry. apply product_pair_unique. split; apply comp_id_r.
  - apply comp_id_r.
Qed.

(** This interpretation preserves the terminal and product universal properties. *)

(** 此解释保持终对象与积的泛性质。 *)

Program Definition TypeInterpretF_IsCartF
  : @IsCartF _ _ (TyCat_HasTerminal B) (TyCat_HasProduct B) TypeInterpretF
  :=
  {|IsCartF_preservesTerminal := {|fct_terminal := terminal_universal|}
  ; IsCartF_preservesProduct := {|fct_product X Y := _|}
  |}.
Next Obligation.
  refine (product_cone_equiv _ _ (@product_universal C
    (CartCat_hasProduct C) (TyI I X) (TyI I Y))).
  - symmetry. apply comp_id_r.
  - symmetry. apply comp_id_r.
Defined.

End TypeInterpretation.

(** ** Preservation of Exponentials by Interpretation

    Keep [C] and [I] fixed and reuse the interpretation functor's cartesian
    structure. Compute the product inverse and exponential comparison to prove
    it is a CCC functor. *)

(** ** 解释对指数结构的保持

    保持 [C]、[I] 固定，复用解释函子的笛卡尔结构，计算积逆及指数比较，证明它是 CCC 函子。 *)

Section TypeStructurePreservation.
Universes b e l.
Context {B : Type@{b}} {C : CCC} (I : B → @Ob C).
Let F
  : Fct (TyCat@{b e l} B) C
  := TypeInterpretF I.
Local Existing Instance TypeInterpretF_IsCartF.

(** The product comparison is the identity up to specified equality. *)

(** 积比较在指定相等下为恒等。 *)

Lemma type_interp_product_inv (X Y : Ty B)
  : fct_product_inv F
      (PC := TyCat_HasProduct B)
      (PD := CartCat_hasProduct C) X Y ≈ id.
Proof.
  pose proof (fct_product_inv_β F
    (PC := TyCat_HasProduct B)
    (PD := CartCat_hasProduct C)
    X Y) as [H1 H2].
  assert (P1 : fmap F (@Cats.Cat.Product.Core.π1
    (TyCat@{b e l} B) (TyCat_HasProduct B) X Y) ≈
      π1 (X := TyI I X) (Y := TyI I Y)).
  { exact (type_interp_π1 I X Y). }
  assert (P2 : fmap F (@Cats.Cat.Product.Core.π2
    (TyCat@{b e l} B) (TyCat_HasProduct B) X Y) ≈
      π2 (X := TyI I X) (Y := TyI I Y)).
  { exact (type_interp_π2 I X Y). }
  rewrite P1 in H1. rewrite P2 in H2.
  transitivity (⟨π1 (X := TyI I X) (Y := TyI I Y), π2⟩).
  - apply product_pair_unique. split; assumption.
  - symmetry. apply product_pair_unique. split; apply (@comp_id_r C).
Qed.

(** The exponential comparison is also the identity up to specified equality. *)

(** 指数比较也在指定相等下为恒等。 *)

Lemma type_interp_exp_cmp (X Y : Ty B)
  : fct_exp_cmp F
      (PC := TyCat_HasProduct B)
      (EC := TyCat_HasExponential B)
      (PD := CartCat_hasProduct C) (ED := CCC_hasExponential C) X Y
    ≈ id.
Proof.
  assert (Pev : fmap F (@Cats.Cat.Exponential.Core.eval
    (TyCat@{b e l} B) (TyCat_HasProduct B) (TyCat_HasExponential B) X Y) ≈
    @Cats.Cat.Exponential.Core.eval C (CartCat_hasProduct C)
      (CCC_hasExponential C) (TyI I X) (TyI I Y)).
  { exact (type_interp_eval I X Y). }
  pose proof (type_interp_product_inv (ty_arr X Y) X) as HP.
  unfold fct_product_inv in HP.
  unfold fct_exp_cmp, exp_cmp.
  rewrite HP, Pev.
  etransitivity.
  - apply (@exp_curry_proper C (CartCat_hasProduct C)
      (CCC_hasExponential C) (TyI I X) (TyI I Y)
      (TyI I Y ^ TyI I X)%ob).
    exact (@comp_id_r C _ _ (@Cats.Cat.Exponential.Core.eval C
      (CartCat_hasProduct C)
        (CCC_hasExponential C) (TyI I X) (TyI I Y))).
  - apply exp_curry_eval.
Qed.

(** The recursively constructed interpretation is a CCC functor. *)

(** 递归构造的解释是 CCC 函子。 *)

Program Definition TypeInterpretF_IsCCCF
  : @IsCCCF (TyCat_CCC B) C F
  :=
  let cart := TypeInterpretF_IsCartF I in
  {|IsCCCF_preservesTerminal := IsCartF_preservesTerminal cart
  ; IsCCCF_preservesProduct := IsCartF_preservesProduct cart
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  exists id. split; unfold is_linv_of, is_rinv_of;
    [rewrite (@comp_id_l C) | rewrite (@comp_id_r C)];
    apply type_interp_exp_cmp.
Defined.

End TypeStructurePreservation.
