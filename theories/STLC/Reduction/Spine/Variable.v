From Cats.STLC Require Export
  Reduction.Spine.Elimination
  Reduction.Head.

(** * Variable-Headed Raw Elimination Chains

    A context position determines the declared head type. From that type
    a forward spine determines every argument type, while a terminal
    binding marker retains the displayed result type. Extract this view
    from raw terms and embed it back without changing their syntax.

    The view allows arbitrary arguments, including beta redexes. It
    therefore covers blocked head-normal terms that are not eta-long
    neutrals. No equality decision on labels is used. *)

(** * 以变量为头部的原始消去链

    上下文位置确定声明的头部类型。由该类型出发，前向消去链确定每个实参
    类型，而终端绑定标记保留显示的结果类型。从原始项提取此视图，再嵌回时
    不改变语法。

    视图允许任意实参，包括 β 可归约式。因此它覆盖不属于 η 长中性项的
    阻塞头正规项。不使用标签相等判定。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_ren_scope.

(** ** Context Positions and Spines

    Keep the argument context [Γ] fixed while searching declarations in
    [Δ]. Older positions retain their sum tags; a newest position stores
    a spine at exactly its declared type. *)

(** ** 上下文位置与消去链

    保持实参上下文 [Γ] 固定，在 [Δ] 中搜索声明。旧位置保留和类型标签；
    最新位置存储精确位于其声明类型的消去链。 *)

Section VariableSpines.
Context {B : Type} (Γ : Ctx B).

(** A declaration position with a spine producing result type [A]. *)

(** 声明位置及产生结果类型 [A] 的消去链。 *)

Fixpoint VariableSpine (Δ : Ctx B) (A : Ty B)
  : Type
  := match Δ with
     | ctx_empty => Empty_set
     | ctx_snoc Θ D => VariableSpine Θ A + AlignedSpine Γ D A
     end.

(** A variable starts with an empty spine and its original marker. *)

(** 变量从空消去链及其原标记出发。 *)

Fixpoint variable_spine (Δ : Ctx B) (A : Ty B)
  : Var Δ A → VariableSpine Δ A.
Proof.
  destruct Δ as [| Δ D]; cbn; intros x;
    [exact (match x with end) |].
  destruct x as [x | x].
  - exact (inl (variable_spine Δ A x)).
  - exact (inr (inl x)).
Defined.

(** Embed through a supplied context map. All stored arguments already
    live in [Γ], so this map acts only on the head variable. *)

(** 沿给定上下文映射嵌入。所有存储实参已位于 [Γ]，映射仅作用于头部变量。 *)

Fixpoint embed_variable_spine (Δ : Ctx B) (A : Ty B)
  : VariableSpine Δ A → Ren Γ Δ → Tm Γ A.
Proof.
  destruct Δ as [| Δ D]; cbn; intros p ρ;
    [exact (match p with end) |].
  destruct p as [p | p].
  - exact (embed_variable_spine Δ A p (λ T x, ρ T (var_succ x))).
  - exact (embed_spine p (# (ρ D var_zero))).
Defined.

(** Empty spines recover the supplied typed variable, including its
    marker. No equation between context-map functions is needed. *)

(** 空消去链恢复给定的带类型变量及其标记，不需要上下文映射函数间的等式。 *)

Definition embed_variable_spine_var (Δ : Ctx B)
  : ∀ (A : Ty B) (x : Var Δ A) (ρ : Ren Γ Δ),
      embed_variable_spine Δ A (variable_spine Δ A x) ρ = # (ρ A x).
Proof.
  induction Δ as [| Δ ih D]; intros A x ρ;
    [exact (match x with end) |].
  destruct x as [x | x]; cbn.
  - exact (ih A x (λ T y, ρ T (var_succ y))).
  - destruct x. reflexivity.
Defined.

(** Append left projection at the selected context position. *)

(** 在选定上下文位置处追加左投影。 *)

Fixpoint variable_spine_fst (Δ : Ctx B) (A U : Ty B)
  : VariableSpine Δ (A × U) → VariableSpine Δ A.
Proof.
  destruct Δ as [| Δ D]; cbn; intros p;
    [exact (match p with end) |].
  destruct p as [p | p].
  - exact (inl (variable_spine_fst Δ A U p)).
  - exact (inr (spine_fst p)).
Defined.

(** Append right projection without changing the head position. *)

(** 追加右投影而不改变头部位置。 *)

Fixpoint variable_spine_snd (Δ : Ctx B) (A U : Ty B)
  : VariableSpine Δ (A × U) → VariableSpine Δ U.
Proof.
  destruct Δ as [| Δ D]; cbn; intros p;
    [exact (match p with end) |].
  destruct p as [p | p].
  - exact (inl (variable_spine_snd Δ A U p)).
  - exact (inr (spine_snd p)).
Defined.

(** Append application; the raw argument is retained in [Γ]. *)

(** 追加应用；原始实参保留在 [Γ] 中。 *)

Fixpoint variable_spine_app (Δ : Ctx B) (A U : Ty B) (a : Tm Γ A)
  : VariableSpine Δ (A ⇒ U) → VariableSpine Δ U.
Proof.
  destruct Δ as [| Δ D]; cbn; intros p;
    [exact (match p with end) |].
  destruct p as [p | p].
  - exact (inl (variable_spine_app Δ A U a p)).
  - exact (inr (spine_app p a)).
Defined.

(** Projection extension commutes with embedding pointwise. *)

(** 投影延伸与嵌入逐点交换。 *)

Definition embed_variable_spine_fst (Δ : Ctx B)
  : ∀ (A U : Ty B) (p : VariableSpine Δ (A × U)) (ρ : Ren Γ Δ),
      embed_variable_spine Δ A (variable_spine_fst Δ A U p) ρ =
      π₁ (embed_variable_spine Δ (A × U) p ρ).
Proof.
  induction Δ as [| Δ ih D]; intros A U p ρ;
    [exact (match p with end) |].
  destruct p as [p | p]; cbn.
  - exact (ih A U p (λ T x, ρ T (var_succ x))).
  - exact (embed_spine_fst p (# (ρ D var_zero))).
Defined.

(** The right projection has the same pointwise law. *)

(** 右投影满足相同的逐点定律。 *)

Definition embed_variable_spine_snd (Δ : Ctx B)
  : ∀ (A U : Ty B) (p : VariableSpine Δ (A × U)) (ρ : Ren Γ Δ),
      embed_variable_spine Δ U (variable_spine_snd Δ A U p) ρ =
      π₂ (embed_variable_spine Δ (A × U) p ρ).
Proof.
  induction Δ as [| Δ ih D]; intros A U p ρ;
    [exact (match p with end) |].
  destruct p as [p | p]; cbn.
  - exact (ih A U p (λ T x, ρ T (var_succ x))).
  - exact (embed_spine_snd p (# (ρ D var_zero))).
Defined.

(** Application extension likewise preserves the exact raw argument. *)

(** 应用延伸同样保持精确的原始实参。 *)

Definition embed_variable_spine_app (Δ : Ctx B)
  : ∀ (A U : Ty B) (a : Tm Γ A)
      (p : VariableSpine Δ (A ⇒ U)) (ρ : Ren Γ Δ),
      embed_variable_spine Δ U (variable_spine_app Δ A U a p) ρ =
      embed_variable_spine Δ (A ⇒ U) p ρ · a.
Proof.
  induction Δ as [| Δ ih D]; intros A U a p ρ;
    [exact (match p with end) |].
  destruct p as [p | p]; cbn.
  - exact (ih A U a p (λ T x, ρ T (var_succ x))).
  - exact (embed_spine_app p a (# (ρ D var_zero))).
Defined.

End VariableSpines.

Arguments VariableSpine {B} Γ Δ A.

(** ** Extracting the Variable-Headed View

    Fix arbitrary labels and inspect raw constructors. Introductions
    have no such view. Elimination extends the principal child's view;
    arguments are neither searched nor normalized. *)

(** ** 提取变量头视图

    固定任意标签并检查原始构造器。引入形式没有此视图。消去延伸主要子项的
    视图；实参既不被搜索，也不被正规化。 *)

Section SpineExtraction.
Context {B : Type}.

(** Optional inferred-type view of a raw elimination chain. *)

(** 原始消去链的可选推断类型视图。 *)

Fixpoint variable_spine_view {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : option (VariableSpine Γ Γ A)
  := match t in Tm Γ A return option (VariableSpine Γ Γ A) with
     | tm_var x => Some (variable_spine _ _ _ x)
     | tm_fst p => option_map (variable_spine_fst _ _ _ _)
         (@variable_spine_view _ _ p)
     | tm_snd p => option_map (variable_spine_snd _ _ _ _)
         (@variable_spine_view _ _ p)
     | tm_app f a => option_map (variable_spine_app _ _ _ _ a)
         (@variable_spine_view _ _ f)
     | _ => None
     end.

(** Re-embed a view using the original context positions. *)

(** 使用原上下文位置重新嵌入视图。 *)

Definition embed_variable_view {Γ : Ctx B} {A : Ty B}
    (p : VariableSpine Γ Γ A)
  : Tm Γ A
  := embed_variable_spine Γ Γ A p idRen.

(** Extraction preserves native raw syntax, not just beta/eta equations.
    The statement compares terms only, never equality of view witnesses. *)

(** 提取保持原始语法的原生相等，而不只是 βη 方程。陈述只比较项，不比较
    视图见证的相等。 *)

Definition variable_spine_view_reconstruct {Γ : Ctx B} {A : Ty B}
    (t : Tm Γ A)
  : ∀ p, variable_spine_view t = Some p → embed_variable_view p = t.
Proof.
  induction t; intros p h; cbn [variable_spine_view] in h;
    try discriminate h.
  - injection h as h. subst p. apply embed_variable_spine_var.
  - destruct (variable_spine_view t) as [q |] eqn:view;
      cbn in h; [| discriminate h].
    injection h as h. subst p.
    unfold embed_variable_view. rewrite embed_variable_spine_fst.
    exact (f_equal tm_fst (IHt q eq_refl)).
  - destruct (variable_spine_view t) as [q |] eqn:view;
      cbn in h; [| discriminate h].
    injection h as h. subst p.
    unfold embed_variable_view. rewrite embed_variable_spine_snd.
    exact (f_equal tm_snd (IHt q eq_refl)).
  - destruct (variable_spine_view t1) as [q |] eqn:view;
      cbn in h; [| discriminate h].
    injection h as h. subst p.
    unfold embed_variable_view. rewrite embed_variable_spine_app.
    exact (f_equal (λ f, f · t2) (IHt1 q eq_refl)).
Defined.

(** At product type, absence of a pair introduction leaves an outer
    variable or elimination. Other result types make no assertion. *)

(** 在积类型处，配对引入缺失意味着最外层为变量或消去。其他结果类型不作
    断言。 *)

Definition product_absent_neutral {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : match A as T return Tm Γ T → Type with
    | ty_prod D V => λ t, pair_parts t = None → is_neutral_tm t
    | _ => λ _, unit
    end t.
Proof.
  destruct t; cbn; try exact tt;
    try (destruct A; cbn; exact tt || exact (λ _, tt));
    try (destruct U; cbn; exact tt || exact (λ _, tt)).
  intros h. discriminate h.
Defined.

(** At function type the corresponding observer is the lambda body. *)

(** 在函数类型处，对应观测为 λ 项体。 *)

Definition function_absent_neutral {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : match A as T return Tm Γ T → Type with
    | ty_arr D V => λ t, lambda_body t = None → is_neutral_tm t
    | _ => λ _, unit
    end t.
Proof.
  destruct t; cbn; try exact tt;
    try (destruct A; cbn; exact tt || exact (λ _, tt));
    try (destruct U; cbn; exact tt || exact (λ _, tt)).
  intros h. discriminate h.
Defined.

(** Every neutral head-terminal term has a variable-headed view, even
    when its arguments contain redexes. This is a constructive discovery
    of a view, not a uniqueness claim about differently aligned views. *)

(** 每个外层中性、头部终止的项都有变量头视图，即使实参中有可归约式。
    这是构造性地发现视图，不声称不同对齐视图之间的唯一性。 *)

Definition head_terminal_variable_spine {Γ : Ctx B} {A : Ty B}
    (t : Tm Γ A)
  : head_contractum t = None → is_neutral_tm t →
      ∃ p, variable_spine_view t = Some p.
Proof.
  induction t; intros terminal neutral; cbn in neutral;
    try exact (match neutral with end).
  - exists (variable_spine Γ Γ A v). reflexivity.
  - cbn [head_contractum] in terminal.
    destruct (pair_parts t) as [[a u] |] eqn:parts;
      [discriminate terminal |].
    destruct (head_contractum t) as [u |] eqn:step;
      cbn in terminal; [discriminate terminal |].
    destruct (IHt eq_refl (product_absent_neutral t parts)) as [p view].
    exists (variable_spine_fst Γ Γ A U p).
    cbn [variable_spine_view]. rewrite view. reflexivity.
  - cbn [head_contractum] in terminal.
    destruct (pair_parts t) as [[a u] |] eqn:parts;
      [discriminate terminal |].
    destruct (head_contractum t) as [u |] eqn:step;
      cbn in terminal; [discriminate terminal |].
    destruct (IHt eq_refl (product_absent_neutral t parts)) as [p view].
    exists (variable_spine_snd Γ Γ A U p).
    cbn [variable_spine_view]. rewrite view. reflexivity.
  - cbn [head_contractum] in terminal.
    destruct (lambda_body t1) as [q |] eqn:body;
      [discriminate terminal |].
    destruct (head_contractum t1) as [u |] eqn:step;
      cbn in terminal; [discriminate terminal |].
    destruct (IHt1 eq_refl (function_absent_neutral t1 body)) as [p view].
    exists (variable_spine_app Γ Γ A U t2 p).
    cbn [variable_spine_view]. rewrite view. reflexivity.
Defined.

(** Every non-pair product head at the remaining eta-root boundary has
    an inferred-type view that reconstructs it natively. This includes
    the blocked projection and application targets, but does not yet
    prove joint injectivity of their two projection views. *)

(** 剩余 η 根边界处每个非配对积头部都有能原生重构它的推断类型视图。这
    包括阻塞的投影及应用目标，但尚未证明其两个投影视图联合单射。 *)

Definition head_terminal_product_spine {Γ : Ctx B} {A U : Ty B}
    (t : Tm Γ (A × U)) (terminal : head_contractum t = None)
    (parts : pair_parts t = None)
  : ∃ p, variable_spine_view t = Some p ∧ embed_variable_view p = t.
Proof.
  destruct (head_terminal_variable_spine t terminal
    (product_absent_neutral t parts)) as [p view].
  exists p. exact (view, variable_spine_view_reconstruct t p view).
Defined.

End SpineExtraction.

(** * Joint Recovery from Projected Elimination Spines

    The declared head type fixes every forward elimination and argument
    type. Two projection extensions therefore retain a common prefix;
    their final markers jointly recover the original product marker.
    Comparing both extensions also distinguishes an empty spine from a
    nonempty one, without comparing hidden type annotations. *)

(** * 从投影消去链联合恢复

    声明的头部类型确定每个前向消去及实参类型。因此两个投影延伸保持共同
    前缀，其终端标记联合恢复原积标记。同时比较两个延伸还可区分空链与非空
    链，无须比较隐藏的类型注解。 *)

(** ** Recovering a Spine at a Fixed Declaration

    Fix arbitrary labels, a raw argument context and a product result.
    Equality here compares canonical spine codes, including their retained
    raw arguments and markers; no equality of arbitrary law fields is used. *)

(** ** 在固定声明处恢复消去链

    固定任意标签、原始实参上下文及积结果。此处的相等比较规范消去链编码，
    包括所保留的原始实参与标记，不使用任意定律字段之间的相等。 *)

Section SpineRecovery.
Context {B : Type} (Γ : Ctx B) {A U : Ty B}.

(** Both projection extensions jointly determine the original spine.
    Their first tags separate a leaf from an existing continuation; equal
    continuations reduce the question to their common child. *)

(** 两个投影延伸联合确定原消去链。第一次消去的标签区分叶端与已有后续；
    相同后续将问题归结到共同子项。 *)

Definition spine_projections_injective (D : Ty B)
  : ∀ (p q : AlignedSpine Γ D (A × U)),
      spine_fst p = spine_fst q → spine_snd p = spine_snd q → p = q.
Proof.
  induction D as [b | | D ihD V ihV | D ihD V ihV];
    intros [x | p] [y | q] left right.
  all: try exact (match product_marker_left (new_var_inv x) with end).
  all: try exact (match product_marker_left (new_var_inv y) with end).
  all: try exact (match p with end).
  all: try exact (match q with end).
  - cbn in left, right.
    injection left as left. injection right as right.
    pose proof (f_equal new_var_inv left) as l.
    pose proof (f_equal new_var_inv right) as r.
    rewrite (new_var_inv_inv (product_marker_left (new_var_inv x))),
      (new_var_inv_inv (product_marker_left (new_var_inv y))) in l.
    rewrite (new_var_inv_inv (product_marker_right (new_var_inv x))),
      (new_var_inv_inv (product_marker_right (new_var_inv y))) in r.
    pose proof (product_marker_projections_injective
      (new_var_inv x) (new_var_inv y) l r) as same.
    pose proof (f_equal new_var_inv same) as back.
    rewrite !new_var_inv_inv in back. f_equal. exact back.
  - destruct q as [[y | q] | [y | q]];
      cbn in left, right; discriminate left || discriminate right.
  - destruct p as [[x | p] | [x | p]];
      cbn in left, right; discriminate left || discriminate right.
  - destruct p as [p | p], q as [q | q].
    + assert (same : p = q).
      { apply ihD.
        - destruct p, q; cbn in left |- *; congruence.
        - destruct p, q; cbn in right |- *; congruence. }
      subst q. reflexivity.
    + destruct p, q; cbn in left; discriminate left.
    + destruct p, q; cbn in left; discriminate left.
    + assert (same : p = q).
      { apply ihV.
        - destruct p, q; cbn in left |- *; congruence.
        - destruct p, q; cbn in right |- *; congruence. }
      subst q. reflexivity.
  - destruct p as [a p], q as [c q].
    assert (args : a = c).
    { destruct p, q; cbn in left; congruence. }
    subst c. assert (same : p = q).
    { apply ihV.
      - destruct p, q; cbn in left |- *; congruence.
      - destruct p, q; cbn in right |- *; congruence. }
    subst q. reflexivity.
Defined.

End SpineRecovery.

(** ** Retaining the Context Position

    Keep the raw argument context fixed while ranging over head
    declarations. The sum tags retain positions before the spine at the
    selected declaration is compared. *)

(** ** 保持上下文位置

    遍历头部声明时保持原始实参上下文固定。先由和类型标签保持位置，再比较
    选定声明处的消去链。 *)

Section VariableSpineRecovery.
Context {B : Type} (Γ : Ctx B) {A U : Ty B}.

(** Joint recovery also retains the original variable position. *)

(** 联合恢复同时保持原变量的位置。 *)

Definition variable_spine_projections_injective (Δ : Ctx B)
  : ∀ (p q : VariableSpine Γ Δ (A × U)),
      variable_spine_fst Γ Δ A U p = variable_spine_fst Γ Δ A U q →
      variable_spine_snd Γ Δ A U p = variable_spine_snd Γ Δ A U q →
      p = q.
Proof.
  induction Δ as [| Δ ih D]; intros p q left right;
    [exact (match p with end) |].
  destruct p as [p | p], q as [q | q]; cbn in left, right;
    try discriminate left.
  - injection left as left. injection right as right.
    f_equal. exact (ih p q left right).
  - injection left as left. injection right as right.
    f_equal. exact (spine_projections_injective Γ D p q left right).
Defined.

End VariableSpineRecovery.

(** ** Recovering Raw Variable-Headed Terms

    Fix arbitrary labels. One inferred spine view and the two native
    projection equations discover the other view and identify their codes.
    Reconstruction then identifies terms, retaining all raw arguments. *)

(** ** 恢复变量头原始项

    固定任意标签。一个推断消去链视图及两个原生投影等式发现另一视图，并
    识别两者的编码。随后由重构识别项，保持全部原始实参。 *)

Section TermRecovery.
Context {B : Type}.

(** Having a variable-headed view suffices for joint projection recovery;
    neither beta normalization nor a decision about labels is needed. *)

(** 具有变量头视图即足以进行联合投影恢复，无须 β 正规化或标签判定。 *)

Definition variable_headed_product_projections_injective
    {Γ : Ctx B} {A U : Ty B} (t v : Tm Γ (A × U))
    (p : VariableSpine Γ Γ (A × U))
    (view : variable_spine_view t = Some p)
    (left : π₁ t = π₁ v) (right : π₂ t = π₂ v)
  : t = v.
Proof.
  pose proof (f_equal (λ r : Tm Γ A, variable_spine_view r) left)
    as first.
  cbn [variable_spine_view] in first. rewrite view in first.
  destruct (variable_spine_view v) as [q |] eqn:other;
    cbn in first; [| discriminate first].
  injection first as first.
  pose proof (f_equal (λ r : Tm Γ U, variable_spine_view r) right)
    as second.
  cbn [variable_spine_view] in second.
  rewrite view, other in second. cbn in second.
  injection second as second.
  pose proof (variable_spine_projections_injective Γ Γ p q first second)
    as same.
  subst q.
  exact (eq_trans (eq_sym (variable_spine_view_reconstruct t p view))
    (variable_spine_view_reconstruct v p other)).
Defined.

(** At a head-terminal non-pair product term the required view is
    constructed by the integrated extraction theorem. No property of
    the other term or its arguments is assumed. *)

(** 对于头部终止的非配对积项，所需视图由已集成的提取定理构造。不假设另一
    项及其实参的任何性质。 *)

Definition head_terminal_product_projections_injective
    {Γ : Ctx B} {A U : Ty B} (t v : Tm Γ (A × U))
    (terminal : head_contractum t = None) (parts : pair_parts t = None)
    (left : π₁ t = π₁ v) (right : π₂ t = π₂ v)
  : t = v.
Proof.
  destruct (head_terminal_product_spine t terminal parts) as [p [view _]].
  exact (variable_headed_product_projections_injective t v p view
    left right).
Defined.

End TermRecovery.
