From Cats.STLC Require Export
  Renaming
  Reduction.Core.
From Cats.Set.Relation Require Import
  Compatible.

(** * Partial Renaming and Removing an Unused Variable

    A partial renaming can refuse an unavailable variable. Its action on
    terms succeeds exactly when every requested variable is available.
    Under a binder, the new variable is always available and older
    variables follow the original partial assignment.

    This gives a transparent left inverse of weakening. In particular,
    weakening is injective on raw typed terms without any decision on
    base labels or uniqueness of identity proofs. This is useful when
    comparing the weakened functions in eta sources. *)

(** * 部分重命名与移除未使用变量

    部分重命名可以拒绝不可用变量。它对项的作用成功，当且仅当所需的每个变量
    均可用。进入绑定时，新变量总是可用，旧变量遵循原部分赋值。

    由此得到弱化的透明左逆。特别地，弱化对原始带类型项是单射，无须判定
    基标签或假定恒等证明唯一性。这可用于比较 η 来源中的弱化函数。 *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_ren_scope.

(** ** Partial Variable Assignments

    Fix arbitrary base labels. Optional results retain available variables;
    failure carries no invented term or default variable. *)

(** ** 部分变量赋值

    固定任意基标签。可选结果保留可用变量；失败时不凭空提供项或默认变量。 *)

Section PartialAssignments.
Context {B : Type}.

(** A type-preserving partial assignment of variables. *)

(** 保持类型的部分变量赋值。 *)

Definition PartialRen (Δ Γ : Ctx B)
  : Type
  := ∀ A, Var Γ A → option (Var Δ A).

(** Compare partial assignments pointwise, without equality of functions. *)

(** 逐点比较部分赋值，不使用函数相等。 *)

Definition PartialRenEq {Γ Δ : Ctx B} (ρ τ : PartialRen Δ Γ)
  : Type
  := ∀ A x, ρ A x = τ A x.

Infix "≈PRen" := PartialRenEq
  (at level 70, no associativity)
  : stlc_ren_scope.

(** Pointwise equality is an equivalence relation. *)

(** 逐点相等是等价关系。 *)

Global Instance PartialRenEq_Equivalence {Γ Δ : Ctx B}
  : Equivalence (@PartialRenEq Γ Δ).
Proof.
  split.
  - intros ρ A x. reflexivity.
  - intros ρ τ h A x. symmetry. apply h.
  - intros ρ τ ν h k A x. transitivity (τ A x); [apply h | apply k].
Defined.

(** Lift under a binder, keeping the newest variable available. *)

(** 在绑定下提升，保持最新变量可用。 *)

Definition partial_ren_lift {Γ Δ : Ctx B} {A : Ty B}
    (ρ : PartialRen Δ Γ)
  : PartialRen (Δ ▻ A) (Γ ▻ A)
  := λ U x, match x with
      | inl y => option_map var_succ (ρ U y)
      | inr y => Some (inr y)
      end.

(** Binder lifting respects pointwise equality. *)

(** 绑定提升保持逐点相等。 *)

Global Instance partial_ren_lift_proper {Γ Δ : Ctx B} {A : Ty B}
  : Proper (PartialRenEq ==> PartialRenEq) (@partial_ren_lift Γ Δ A).
Proof.
  intros ρ τ h U [x | x]; cbn [partial_ren_lift].
  - rewrite h. reflexivity.
  - reflexivity.
Defined.

(** Structural action; failure of any child propagates to its parent. *)

(** 结构作用；任一子项的失败均传播至其父项。 *)

Fixpoint partial_rename {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : ∀ Δ : Ctx B, PartialRen Δ Γ → option (Tm Δ A).
Proof.
  destruct t as [Γ A x | Γ | Γ A U t u | Γ A U t |
    Γ A U t | Γ A U t | Γ A U t u]; intros Δ ρ.
  - exact (option_map tm_var (ρ A x)).
  - exact (Some tm_unit).
  - exact (match partial_rename _ _ t Δ ρ,
        partial_rename _ _ u Δ ρ with
      | Some t', Some u' => Some (⟨t', u'⟩)
      | _, _ => None
      end).
  - exact (option_map tm_fst (partial_rename _ _ t Δ ρ)).
  - exact (option_map tm_snd (partial_rename _ _ t Δ ρ)).
  - exact (option_map tm_lam
      (partial_rename _ _ t (Δ ▻ A) (partial_ren_lift ρ))).
  - exact (match partial_rename _ _ t Δ ρ,
        partial_rename _ _ u Δ ρ with
      | Some t', Some u' => Some (t' · u')
      | _, _ => None
      end).
Defined.

(** Term action respects the specified equality of partial assignments. *)

(** 项作用保持部分赋值的指定相等。 *)

Lemma partial_rename_proper {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : ∀ (Δ : Ctx B) (ρ τ : PartialRen Δ Γ),
      ρ ≈PRen τ → partial_rename t Δ ρ = partial_rename t Δ τ.
Proof.
  induction t; intros Δ ρ τ h; cbn [partial_rename].
  - rewrite h. reflexivity.
  - reflexivity.
  - rewrite (IHt1 Δ ρ τ h), (IHt2 Δ ρ τ h). reflexivity.
  - rewrite (IHt Δ ρ τ h). reflexivity.
  - rewrite (IHt Δ ρ τ h). reflexivity.
  - rewrite (IHt (Δ ▻ A) _ _ (partial_ren_lift_proper _ _ h)).
    reflexivity.
  - rewrite (IHt1 Δ ρ τ h), (IHt2 Δ ρ τ h). reflexivity.
Defined.

(** A commuting square of variable assignments lifts under a binder. *)

(** 变量赋值的交换方块在绑定下提升。 *)

Lemma partial_ren_lift_square {Γ Δ Θ Ξ : Ctx B} {A : Ty B}
    (ρ : Ren Δ Γ) (σ : PartialRen Ξ Δ)
    (τ : Ren Ξ Θ) (θ : PartialRen Θ Γ)
    (h : ∀ U x, σ U (ρ U x) = option_map (τ U) (θ U x))
  : ∀ U x, partial_ren_lift (A := A) σ U ((ρ^↑Ren) U x) =
      option_map ((τ^↑Ren) U) (partial_ren_lift θ U x).
Proof.
  intros U [x | x]; cbn [ren_lift partial_ren_lift].
  - rewrite h. destruct (θ U x); reflexivity.
  - reflexivity.
Defined.

(** A commuting square on variables induces a commuting square on terms.
    This single law covers restriction before or after total renaming. *)

(** 变量上的交换方块诱导项上的交换方块。同一个律覆盖在全重命名之前或之后
    作限制的情形。 *)

Lemma partial_rename_square {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : ∀ (Δ Θ Ξ : Ctx B) (ρ : Ren Δ Γ) (σ : PartialRen Ξ Δ)
      (τ : Ren Ξ Θ) (θ : PartialRen Θ Γ),
      (∀ U x, σ U (ρ U x) = option_map (τ U) (θ U x)) →
      partial_rename t⟨ρ⟩ Ξ σ =
        option_map (λ v, v⟨τ⟩) (partial_rename t Θ θ).
Proof.
  induction t; intros Δ Θ Ξ ρ σ τ θ h; cbn [rename partial_rename].
  - rewrite h. destruct (θ A v); reflexivity.
  - reflexivity.
  - rewrite (IHt1 Δ Θ Ξ ρ σ τ θ h), (IHt2 Δ Θ Ξ ρ σ τ θ h).
    destruct (partial_rename t1 Θ θ), (partial_rename t2 Θ θ);
      reflexivity.
  - rewrite (IHt Δ Θ Ξ ρ σ τ θ h).
    destruct (partial_rename t Θ θ); reflexivity.
  - rewrite (IHt Δ Θ Ξ ρ σ τ θ h).
    destruct (partial_rename t Θ θ); reflexivity.
  - rewrite (IHt (Δ ▻ A) (Θ ▻ A) (Ξ ▻ A)
      (ρ^↑Ren) (partial_ren_lift σ) (τ^↑Ren) (partial_ren_lift θ)
      (partial_ren_lift_square ρ σ τ θ h)).
    destruct (partial_rename t (Θ ▻ A) (partial_ren_lift θ)); reflexivity.
  - rewrite (IHt1 Δ Θ Ξ ρ σ τ θ h), (IHt2 Δ Θ Ξ ρ σ τ θ h).
    destruct (partial_rename t1 Θ θ), (partial_rename t2 Θ θ);
      reflexivity.
Defined.

(** Restriction commutes with weakening into a fresh, retained binder. *)

(** 限制与向一个保留的新绑定作弱化交换。 *)

Definition partial_rename_weaken {Γ Δ : Ctx B} {A U : Ty B}
    (t : Tm Γ U) (σ : PartialRen Δ Γ)
  : partial_rename t⟨@ren_weaken B Γ A⟩ (Δ ▻ A) (partial_ren_lift σ) =
      option_map (λ v, v⟨wkRen⟩) (partial_rename t Δ σ)
  := partial_rename_square t _ _ _ wkRen (partial_ren_lift σ)
      wkRen σ (λ V x, eq_refl).

(** A total section of a partial variable assignment lifts under binders. *)

(** 部分变量赋值的全截面在绑定下提升。 *)

Lemma partial_ren_lift_section {Γ Δ : Ctx B} {A : Ty B}
    (σ : PartialRen Δ Γ) (ρ : Ren Γ Δ)
    (h : ∀ U x y, σ U x = Some y → ρ U y = x)
  : ∀ U x y, partial_ren_lift (A := A) σ U x = Some y →
      (ρ^↑Ren) U y = x.
Proof.
  intros U [x | x] y k; cbn [partial_ren_lift] in k.
  - destruct (σ U x) as [z |] eqn:p; cbn in k; try discriminate k.
    injection k as k. subst y. cbn [ren_lift var_succ].
    f_equal. exact (h U x z p).
  - injection k as k. subst y. reflexivity.
Defined.

(** Whenever restriction succeeds, a section reconstructs the original
    term by total renaming. No equality of assignment functions is used. *)

(** 限制成功时，截面通过全重命名重构原项。不使用赋值函数之间的相等。 *)

Lemma partial_rename_section {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : ∀ (Δ : Ctx B) (σ : PartialRen Δ Γ) (ρ : Ren Γ Δ),
      (∀ U x y, σ U x = Some y → ρ U y = x) →
      ∀ v, partial_rename t Δ σ = Some v → t = v⟨ρ⟩.
Proof.
  induction t; intros Δ σ ρ h v' k; cbn [partial_rename] in k.
  - destruct (σ A v) as [x |] eqn:p; cbn in k; try discriminate k.
    injection k as k. subst v'. cbn [rename]. f_equal.
    symmetry. exact (h A v x p).
  - injection k as k. subst v'. reflexivity.
  - destruct (partial_rename t1 Δ σ) as [x |] eqn:px;
      destruct (partial_rename t2 Δ σ) as [y |] eqn:py;
      try discriminate k.
    injection k as k. subst v'. cbn [rename].
    rewrite <- (IHt1 Δ σ ρ h x px), <- (IHt2 Δ σ ρ h y py).
    reflexivity.
  - destruct (partial_rename t Δ σ) as [x |] eqn:px; try discriminate k.
    injection k as k. subst v'. cbn [rename].
    rewrite <- (IHt Δ σ ρ h x px). reflexivity.
  - destruct (partial_rename t Δ σ) as [x |] eqn:px; try discriminate k.
    injection k as k. subst v'. cbn [rename].
    rewrite <- (IHt Δ σ ρ h x px). reflexivity.
  - destruct (partial_rename t (Δ ▻ A) (partial_ren_lift σ))
      as [x |] eqn:px; try discriminate k.
    injection k as k. subst v'. cbn [rename].
    rewrite <- (IHt (Δ ▻ A) (partial_ren_lift σ) (ρ^↑Ren)
      (partial_ren_lift_section σ ρ h) x px). reflexivity.
  - destruct (partial_rename t1 Δ σ) as [x |] eqn:px;
      destruct (partial_rename t2 Δ σ) as [y |] eqn:py;
      try discriminate k.
    injection k as k. subst v'. cbn [rename].
    rewrite <- (IHt1 Δ σ ρ h x px), <- (IHt2 Δ σ ρ h y py).
    reflexivity.
Defined.

(** Partial left inverses of renamings lift to partial left inverses
    under a fresh binder. This law is pointwise on variables. *)

(** 重命名的部分左逆在新绑定下仍提升为部分左逆。此律在变量上逐点成立。 *)

Lemma partial_ren_lift_inverse {Γ Δ : Ctx B} {A : Ty B}
    (ρ : Ren Δ Γ) (τ : PartialRen Γ Δ)
    (h : ∀ U x, τ U (ρ U x) = Some x)
  : ∀ U x, partial_ren_lift (A := A) τ U ((ρ^↑Ren) U x) = Some x.
Proof.
  intros U [x | x]; cbn [ren_lift partial_ren_lift].
  - rewrite h. reflexivity.
  - reflexivity.
Defined.

(** Variable-level partial inverses extend to every term. All recursive
    calls retain the actual context and result type of the child. *)

(** 变量层面的部分逆扩张到每个项。各递归调用保留子项实际的上下文与结果类型。 *)

Lemma partial_rename_inverse {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : ∀ (Δ : Ctx B) (ρ : Ren Δ Γ) (τ : PartialRen Γ Δ),
      (∀ U x, τ U (ρ U x) = Some x) →
      partial_rename t⟨ρ⟩ Γ τ = Some t.
Proof.
  induction t; intros Δ ρ τ h; cbn [rename partial_rename].
  - rewrite h. reflexivity.
  - reflexivity.
  - rewrite (IHt1 Δ ρ τ h), (IHt2 Δ ρ τ h). reflexivity.
  - rewrite (IHt Δ ρ τ h). reflexivity.
  - rewrite (IHt Δ ρ τ h). reflexivity.
  - rewrite (IHt (Δ ▻ A) (ρ^↑Ren) (partial_ren_lift τ)
      (partial_ren_lift_inverse ρ τ h)). reflexivity.
  - rewrite (IHt1 Δ ρ τ h), (IHt2 Δ ρ τ h). reflexivity.
Defined.

(** Refuse the newest variable, retaining every older variable. *)

(** 拒绝最新变量，保留全部旧变量。 *)

Definition partial_drop {Γ : Ctx B} {A : Ty B}
  : PartialRen Γ (Γ ▻ A)
  := λ U x, match x with inl y => Some y | inr _ => None end.

(** A successful removal witnesses that the term was a weakening. *)

(** 成功的移除见证该项原本就是一次弱化的结果。 *)

Definition partial_drop_section {Γ : Ctx B} {A U : Ty B}
    (t : Tm (Γ ▻ A) U) (v : Tm Γ U)
    (h : partial_rename t Γ partial_drop = Some v)
  : t = v⟨wkRen⟩.
Proof.
  apply (partial_rename_section t Γ partial_drop wkRen); [| exact h].
  intros V [x | x] y k; cbn [partial_drop] in k.
  - injection k as k. subst y. reflexivity.
  - discriminate k.
Defined.

(** Removing a newly added unused variable recovers the original term. *)

(** 移除新增但未使用的变量可恢复原项。 *)

Definition partial_drop_weaken {Γ : Ctx B} {A U : Ty B} (t : Tm Γ U)
  : partial_rename t⟨@ren_weaken B Γ A⟩ Γ partial_drop = Some t
  := partial_rename_inverse t _ wkRen partial_drop (λ V x, eq_refl).

(** Injectivity follows by applying the same partial inverse to both
    terms. This does not require comparing index paths. *)

(** 对两项作用同一个部分逆即得单射性，不需要比较索引路径。 *)

Definition rename_weaken_injective {Γ : Ctx B} {A U : Ty B}
    (t u : Tm Γ U) (h : t⟨@ren_weaken B Γ A⟩ = u⟨wkRen⟩)
  : t = u.
Proof.
  pose proof (f_equal
    (λ v : Tm (Γ ▻ A) U, partial_rename v Γ (@partial_drop Γ A)) h) as k.
  change (partial_rename t⟨@ren_weaken B Γ A⟩ Γ partial_drop =
    partial_rename u⟨@ren_weaken B Γ A⟩ Γ partial_drop) in k.
  rewrite (partial_drop_weaken (A := A) t),
    (partial_drop_weaken (A := A) u) in k.
  now injection k.
Defined.

End PartialAssignments.

(** * Contextual Steps under Partial Renaming

    A partial action need not be defined on every input. The appropriate
    preservation property therefore starts with a defined source and
    constructs a defined target together with its step. If root rules
    have this property, their full contextual closure has it too.
    The argument is independent of beta and eta. *)

(** * 部分重命名下的上下文步骤

    部分作用不必对每个输入有定义。因此适当的保持性质从一个有定义的来源
    出发，构造有定义的目标及其步骤。若根规则有此性质，其完整上下文闭包也
    有此性质。论证独立于 β 和 η。 *)

(** ** Restricting a Defined Source

    Fix arbitrary Type-valued root rules, with separate syntax, evidence
    and auxiliary classification bounds. Unchanged siblings must also
    have defined partial images; the source equation supplies them. *)

(** ** 限制有定义的来源

    固定任意 Type 值根规则，分离语法、证据及辅助分类界。未改变的兄弟项也
    必须有定义的部分像；来源方程提供这些像。 *)

Section PartialSteps.
Universes b e l.
Constraint b <= e, e < l.
Context {B : Type@{b}} (R : TmRelation@{b e l} B).

(** Defined sources have defined targets related by a contextual step. *)

(** 有定义的来源具有由上下文步骤关联的有定义目标。 *)

Definition PartialStep {Γ : Ctx B} {A : Ty B} (t u : Tm Γ A)
  : Type@{e}
  := ∀ (Δ : Ctx B) (σ : PartialRen Δ Γ) (t' : Tm Δ A),
      partial_rename t Δ σ = Some t' →
      ∃ u', partial_rename u Δ σ = Some u' ∧ ContextStep R t' u'.

(** Every one-hole constructor preserves this partial-action property. *)

(** 每个单孔构造器保持此部分作用性质。 *)

Definition partial_step_compatible
  : is_compatible (TmContexts B) (λ i, @PartialStep (fst i) (snd i)).
Proof.
  intros i j c x y ih.
  destruct c as [Γ A U q | Γ A U q | Γ A U | Γ A U |
    Γ A U | Γ A U q | Γ A U q]; intros Δ σ t' h;
    cbn in h.
  - change (match partial_rename x Δ σ, partial_rename q Δ σ with
      | Some a, Some d => Some (⟨a, d⟩) | _, _ => None end = Some t') in h.
    destruct (partial_rename x Δ σ) as [x' |] eqn:px;
      destruct (partial_rename q Δ σ) as [q' |] eqn:pq;
      try discriminate h.
    injection h as h. subst t'.
    destruct (ih Δ σ x' px) as [y' [py s]].
    exists (⟨y', q'⟩). split.
    + change (match partial_rename y Δ σ, partial_rename q Δ σ with
        | Some a, Some d => Some (⟨a, d⟩) | _, _ => None end =
        Some (⟨y', q'⟩)).
      rewrite py, pq. reflexivity.
    + exact (context_step_lift R (op_pair_l q') s).
  - change (match partial_rename q Δ σ, partial_rename x Δ σ with
      | Some a, Some d => Some (⟨a, d⟩) | _, _ => None end = Some t') in h.
    destruct (partial_rename q Δ σ) as [q' |] eqn:pq;
      destruct (partial_rename x Δ σ) as [x' |] eqn:px;
      try discriminate h.
    injection h as h. subst t'.
    destruct (ih Δ σ x' px) as [y' [py s]].
    exists (⟨q', y'⟩). split.
    + change (match partial_rename q Δ σ, partial_rename y Δ σ with
        | Some a, Some d => Some (⟨a, d⟩) | _, _ => None end =
        Some (⟨q', y'⟩)).
      rewrite pq, py. reflexivity.
    + exact (context_step_lift R (op_pair_r q') s).
  - change (option_map tm_fst (partial_rename x Δ σ) = Some t') in h.
    destruct (partial_rename x Δ σ) as [x' |] eqn:px;
      try discriminate h.
    injection h as h. subst t'.
    destruct (ih Δ σ x' px) as [y' [py s]].
    exists (tm_fst y'). split.
    + change (option_map tm_fst (partial_rename y Δ σ) = Some (tm_fst y')).
      rewrite py. reflexivity.
    + exact (context_step_lift R op_fst s).
  - change (option_map tm_snd (partial_rename x Δ σ) = Some t') in h.
    destruct (partial_rename x Δ σ) as [x' |] eqn:px;
      try discriminate h.
    injection h as h. subst t'.
    destruct (ih Δ σ x' px) as [y' [py s]].
    exists (tm_snd y'). split.
    + change (option_map tm_snd (partial_rename y Δ σ) = Some (tm_snd y')).
      rewrite py. reflexivity.
    + exact (context_step_lift R op_snd s).
  - change (option_map tm_lam
      (partial_rename x (Δ ▻ A) (partial_ren_lift σ)) = Some t') in h.
    destruct (partial_rename x (Δ ▻ A) (partial_ren_lift σ))
      as [x' |] eqn:px; try discriminate h.
    injection h as h. subst t'.
    destruct (ih (Δ ▻ A) (partial_ren_lift σ) x' px) as [y' [py s]].
    exists (ƛ y'). split.
    + change (option_map tm_lam
        (partial_rename y (Δ ▻ A) (partial_ren_lift σ)) = Some (ƛ y')).
      rewrite py. reflexivity.
    + exact (context_step_lift R op_lam s).
  - change (match partial_rename x Δ σ, partial_rename q Δ σ with
      | Some a, Some d => Some (a · d) | _, _ => None end = Some t') in h.
    destruct (partial_rename x Δ σ) as [x' |] eqn:px;
      destruct (partial_rename q Δ σ) as [q' |] eqn:pq;
      try discriminate h.
    injection h as h. subst t'.
    destruct (ih Δ σ x' px) as [y' [py s]].
    exists (y' · q'). split.
    + change (match partial_rename y Δ σ, partial_rename q Δ σ with
        | Some a, Some d => Some (a · d) | _, _ => None end =
        Some (y' · q')).
      rewrite py, pq. reflexivity.
    + exact (context_step_lift R (op_app_l q') s).
  - change (match partial_rename q Δ σ, partial_rename x Δ σ with
      | Some a, Some d => Some (a · d) | _, _ => None end = Some t') in h.
    destruct (partial_rename q Δ σ) as [q' |] eqn:pq;
      destruct (partial_rename x Δ σ) as [x' |] eqn:px;
      try discriminate h.
    injection h as h. subst t'.
    destruct (ih Δ σ x' px) as [y' [py s]].
    exists (q' · y'). split.
    + change (match partial_rename q Δ σ, partial_rename y Δ σ with
        | Some a, Some d => Some (a · d) | _, _ => None end =
        Some (q' · y')).
      rewrite pq, py. reflexivity.
    + exact (context_step_lift R (op_app_r q') s).
Defined.

(** Fold contextual derivations into their partial-image property. Root
    stability is the sole rule-specific input. *)

(** 将上下文推导折叠到其部分像性质；根稳定性是唯一依赖具体规则的输入。 *)

Definition context_step_partial
    (root_partial : ∀ Γ A (t u : Tm Γ A), R Γ A t u → PartialStep t u)
    {Γ : Ctx B} {A : Ty B} {t u : Tm Γ A} (h : ContextStep R t u)
  : PartialStep t u
  := context_closure_preserves (TmContexts B) partial_step_compatible
      (λ i, root_partial (fst i) (snd i)) (Γ, A) t u h.

End PartialSteps.
