From Cats.STLC Require Export
  Reduction.Root
  Reduction.Substitution
  Reduction.Normalization.

(** * Head Beta Reduction

    Follow the principal child of a projection or application until its
    introduction is exposed. Contract there, without reducing arguments,
    pair components or lambda bodies. This is one deterministic strategy
    inside full contextual beta reduction, not a new equational theory.
    The computation inspects constructors and uses no label decision. *)

(** * 头部 β 归约

    沿投影或应用的主要子项寻找引入形式，并在那里收缩；不归约实参、配对
    分量或 λ 项体。这是完整上下文 β 归约中的一种确定策略，不是新的等式
    理论。计算只检查构造器，不判定标签相等。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** A Selected Successor

    Fix arbitrary base labels. A successful observation selects exactly
    one beta step. Absence means head termination only; redexes can remain
    in arguments or under introductions. *)

(** ** 选定后继

    固定任意基标签。成功观测恰好选择一个 β 步骤。缺失仅表示头部终止；
    实参中或引入形式之下仍可能存在可归约式。 *)

Section HeadObservation.
Context {B : Type}.

(** Prefer a root contraction; otherwise search the principal child. *)

(** 优先收缩根；否则搜索主要子项。 *)

Fixpoint head_contractum {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : option (Tm Γ A)
  := match t in Tm Γ A return option (Tm Γ A) with
     | tm_fst p =>
         match pair_parts p with
         | Some z => Some (fst z)
         | None => option_map tm_fst (head_contractum p)
         end
     | tm_snd p =>
         match pair_parts p with
         | Some z => Some (snd z)
         | None => option_map tm_snd (head_contractum p)
         end
     | tm_app f a =>
         match lambda_body f with
         | Some q => Some q[a/]
         | None => option_map (λ g, g · a) (head_contractum f)
         end
     | _ => None
     end.

(** If the child is not a pair, the left projection follows its step. *)

(** 子项不是配对时，左投影沿其步骤前进。 *)

Definition head_contractum_fst {Γ : Ctx B} {A U : Ty B}
    (t : Tm Γ (A × U)) (parts : pair_parts t = None)
  : head_contractum (π₁ t) = option_map tm_fst (head_contractum t).
Proof. cbn [head_contractum]. rewrite parts. reflexivity. Defined.

(** The right projection follows the very same child computation. *)

(** 右投影沿完全相同的子项计算前进。 *)

Definition head_contractum_snd {Γ : Ctx B} {A U : Ty B}
    (t : Tm Γ (A × U)) (parts : pair_parts t = None)
  : head_contractum (π₂ t) = option_map tm_snd (head_contractum t).
Proof. cbn [head_contractum]. rewrite parts. reflexivity. Defined.

End HeadObservation.

(** A small Type-valued certificate of the selected edge. Its observation
    is retained, and can be converted to an ordinary beta derivation. *)

(** 选定边的小型 Type 值证书。它保留观测，可转换为普通 β 推导。 *)

Record HeadBetaStep@{b} {B : Type@{b}} {Γ : Ctx B} {A : Ty B}
    (t u : Tm Γ A)
  : Set
  := {
  head_beta_observation : head_contractum@{b b} t = Some u
}.

(** A successful head computation reconstructs a full contextual beta
    witness. Root observations align hidden types before reconstruction;
    recursive cases use the existing constructor compatibility. *)

(** 成功的头部计算重构完整上下文 β 见证。根观测先对齐隐藏类型再重构；
    递归情形复用既有构造器相容性。 *)

Definition head_contractum_beta@{b e l +} {B : Type@{b}}
    {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : ∀ u, head_contractum t = Some u → BetaStep@{b e l b} t u.
Proof.
  induction t; intros u h; cbn [head_contractum] in h;
    try discriminate h.
  - destruct (pair_parts t) as [[a v] |] eqn:parts.
    + apply (context_step_root _). apply root_contractum_beta.
      cbn [root_contractum]. rewrite parts. exact h.
    + destruct (head_contractum t) as [t' |] eqn:step;
        cbn in h; [| discriminate h].
      injection h as h. subst u.
      exact (beta_step_lift op_fst (IHt t' eq_refl)).
  - destruct (pair_parts t) as [[a v] |] eqn:parts.
    + apply (context_step_root _). apply root_contractum_beta.
      cbn [root_contractum]. rewrite parts. exact h.
    + destruct (head_contractum t) as [t' |] eqn:step;
        cbn in h; [| discriminate h].
      injection h as h. subst u.
      exact (beta_step_lift op_snd (IHt t' eq_refl)).
  - destruct (lambda_body t1) as [q |] eqn:body.
    + apply (context_step_root _). apply root_contractum_beta.
      cbn [root_contractum]. rewrite body. exact h.
    + destruct (head_contractum t1) as [t' |] eqn:step;
        cbn in h; [| discriminate h].
      injection h as h. subst u.
      exact (beta_step_lift (op_app_l t2) (IHt1 t' eq_refl)).
Defined.

(** Forget the strategy restriction, retaining a beta witness. *)

(** 忘却策略限制，保留 β 见证。 *)

Definition head_beta_step_beta@{b e l +} {B : Type@{b}}
    {Γ : Ctx B} {A : Ty B} {t u : Tm Γ A} (h : HeadBetaStep t u)
  : BetaStep@{b e l b} t u
  := head_contractum_beta t u (head_beta_observation _ _ h).

(** * Constructive Head Normalization

    The selected head successor is computable. A full beta SN tree bounds
    its iteration, giving a terminal head and a finite strategy path.
    Neither arbitrary successor choice nor a classical termination
    principle is needed. Head normality is weaker than beta normality. *)

(** * 构造性头部正规化

    选定头部后继可计算。完整 β 强归一化树限制其迭代，给出终止头部与有限
    策略路径，无须任意后继选择或经典终止原理。头正规性弱于 β 正规性。 *)

(** ** Retained Strategy Paths

    The result needs only signature and path bounds. Its selected edges
    are small; beta evidence and SN trees enter the construction below. *)

(** ** 保留策略路径

    结果只需签名界与路径界。选定边是小型的；β 证据及强归一化树在以下构造
    才引入。 *)

Section HeadResults.
Universes b p.
Constraint b <= p.
Context {B : Type@{b}}.

(** The result retains the exact endpoint, strategy path and terminal
    observation. It asserts nothing about redexes below that head. *)

(** 结果保留精确端点、策略路径及终止观测，不断言该头部之下没有可归约式。 *)

Record HeadResult {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : Type@{p}
  := {
  head_result_term : Tm Γ A;

  head_result_path : ReflTransClos@{b Set p} HeadBetaStep
    t head_result_term;

  head_result_terminal : head_contractum@{b b} head_result_term = None
}.

End HeadResults.

Arguments head_result_term {B Γ A t} _.
Arguments head_result_path {B Γ A t} _.
Arguments head_result_terminal {B Γ A t} _.

(** ** Forgetting the Strategy Restriction

    A full beta path contains beta edge witnesses, so its bound contains
    their bound. This requirement belongs to the map, not to head results. *)

(** ** 忘却策略限制

    完整 β 路径包含 β 边见证，因此其界容纳边界。此要求属于映射，而非头部
    结果本身。 *)

Section BetaPathMapping.
Universes b e p l.
Constraint b <= e, e <= p, e < l.
Context {B : Type@{b}}.

(** Strategy paths map to full contextual beta paths edge by edge. *)

(** 策略路径逐边映为完整上下文 β 路径。 *)

Definition head_beta_path_beta {Γ : Ctx B} {A : Ty B} {t u : Tm Γ A}
    (h : ReflTransClos@{b Set p} HeadBetaStep t u)
  : ReflTransClos@{b e p} BetaStep@{b e l b} t u
  := rtc_preserves (λ x, x)
      (λ x y k, rtc_step (head_beta_step_beta k)) h.

End BetaPathMapping.

(** ** Following an SN Tree

    Keep beta evidence, strategy paths, SN trees and classification
    independent. The small strategy path need not contain beta evidence,
    and neither tree nor path needs to contain the other. *)

(** ** 跟随强归一化树

    β 证据、策略路径、强归一化树及分类界各自独立。小型策略路径无须容纳
    β 证据，树界与路径界也不必相互容纳。 *)

Section HeadNormalization.
Universes b e p s l.
Constraint b <= e, b <= p, e <= s, e < l.
Context {B : Type@{b}}.

(** Follow the chosen edge through the supplied SN tree. In particular,
    no decidability assumption about the full beta relation is used. *)

(** 沿给定强归一化树跟随选定边；特别地，不假设完整 β 关系可判定。 *)

Definition head_normalize_sn {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
    (tree : SN@{b e s} BetaStep@{b e l b} t)
  : HeadResult@{b p} t.
Proof.
  induction tree as [t next ih].
  destruct (head_contractum t) as [u |] eqn:step.
  - destruct (ih u (head_contractum_beta t u step)) as [z path terminal].
    refine {|head_result_term := z
           ; head_result_path := rtc_cons
               {|head_beta_observation := step|} path
           ; head_result_terminal := terminal
           |}.
  - exact {|head_result_term := t
          ; head_result_path := rtc_refl t
          ; head_result_terminal := step
          |}.
Defined.

(** The established all-term beta SN theorem supplies the tree. *)

(** 既有的全项 β 强归一化定理提供所需树。 *)

Definition head_normalize {Γ : Ctx B} {A : Ty B} (t : Tm Γ A)
  : HeadResult@{b p} t
  := head_normalize_sn t (beta_strong_normalization t).

End HeadNormalization.
