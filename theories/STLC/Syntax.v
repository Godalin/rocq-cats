From Cats Require Export
  STLC.Types.

(** * Intrinsically Typed Simple Syntax

    The signature consists of base type labels, without term constants.
    Contexts are finite snoc lists. Raw syntax uses native equality as its
    concrete structural equality; beta/eta equality is a separate interface. *)

(** * 内在类型化的简单语法

    签名由基类型标签组成，暂不含项常量。上下文为有限后接列表。原始语法以原生
    相等作为具体的结构相等；βη 相等是另外的接口。 *)

(** ** Judgements as indexed data

    A value of [Tm Γ A] represents a derivation that an expression has type
    [A] with the variables listed in [Γ]. The application constructor
    requires a function and an argument in the same context, with matching
    argument types; abstraction extends that context by exactly one type.
    These are typing rules encoded in constructors, not propositions to
    establish after building an untyped tree.

    [Var] uses context positions. In [∅ ▻ A ▻ U], [var_zero] selects the
    newest variable and [var_succ var_zero] the older one. Equal declaration
    types do not identify the two positions. [NewVar] records only the new
    binding, which lets renaming and substitution lift under binders without
    deciding equality of labels or transporting arbitrary equality proofs.
    The signature currently has type labels but no primitive term constants. *)

(** ** 将判断表示为带索引数据

    一个 [Tm Γ A] 的值表示：某表达式在 [Γ] 列出的变量下具有类型 [A]。
    应用构造器要求函数和实参位于同一上下文，并且实参类型匹配；抽象则恰好
    扩张一个类型。这些是编码在构造器中的类型规则，无须先构造无类型树再证明
    类型正确性。

    [Var] 使用上下文位置。在 [∅ ▻ A ▻ U] 中，[var_zero] 选择最新变量，
    [var_succ var_zero] 选择较旧变量。两个声明即使类型相等，位置仍然不同。
    [NewVar] 只记录新绑定，使重命名和替换进入绑定时，无须判定标签相等或运输
    任意相等证明。当前签名只有类型标签，没有原始项常量。 *)

(** ** Reading the theory from its source

    Start here, then read [STLC.Renaming] and [STLC.Substitution] for the
    algebra of changing inputs. [STLC.Equivalence] adds equations;
    [STLC.Set] chooses those equations as setoid equality.

    The categorical construction proceeds through [STLC.Category],
    [STLC.Context], [STLC.Product], [STLC.Packing] and [STLC.Exponential].
    [STLC.CCC] assembles the context model. [STLC.TypeCategory] presents
    the same theory with types as objects, and [STLC.ContextEquivalence]
    compares the two presentations.

    [STLC.Semantics], [STLC.Interpretation] and [STLC.TypeInterpretation]
    construct interpretations. [STLC.Quotation] and [STLC.Comparison]
    connect them back to syntax. Finally [STLC.Equational] asks when two
    given terms are equal, [STLC.Inhabitation] asks for a term, and
    [STLC.Free] characterizes interpretation functors. These are different
    goals sharing the same syntax and categorical constructions. *)

(** ** 从源码阅读整个理论

    从本模块开始，再读 [STLC.Renaming]、[STLC.Substitution]，理解更换输入
    的代数。[STLC.Equivalence] 加入方程，[STLC.Set] 将这些方程选为广集相等。

    范畴构造依次经过 [STLC.Category]、[STLC.Context]、[STLC.Product]、
    [STLC.Packing] 与 [STLC.Exponential]。[STLC.CCC] 组装上下文模型；
    [STLC.TypeCategory] 改以类型为对象呈现同一理论，
    [STLC.ContextEquivalence] 比较两个呈现。

    [STLC.Semantics]、[STLC.Interpretation]、[STLC.TypeInterpretation]
    构造解释，[STLC.Quotation]、[STLC.Comparison] 将其接回语法。最后，
    [STLC.Equational] 询问两个给定项何时相等，[STLC.Inhabitation] 要求一个
    项，[STLC.Free] 刻画解释函子。这些不同目标共享同一套语法与范畴构造。 *)

Declare Scope stlc_ctx_scope.
Delimit Scope stlc_ctx_scope with sctx.
Declare Scope stlc_var_scope.
Delimit Scope stlc_var_scope with svar.
Declare Scope stlc_tm_scope.
Delimit Scope stlc_tm_scope with stm.

(** Ordered contexts with the most recent variable on the right. *)

(** 有序上下文，最新变量位于右端。 *)

Inductive Ctx (B : Type)
  : Type
  :=| ctx_empty : Ctx B
    | ctx_snoc : Ctx B → Ty B → Ctx B.

Arguments ctx_empty {_}.
Arguments ctx_snoc {_} _ _.
Bind Scope stlc_ctx_scope with Ctx.
Notation "'∅'" := ctx_empty : stlc_ctx_scope.
Infix "▻" := ctx_snoc (at level 40, left associativity) : stlc_ctx_scope.
Local Open Scope stlc_ctx_scope.

(** A newly bound variable at its declared type. This small indexed marker
    carries no equality proof to be compared or transported. *)

(** 在声明类型处新绑定的小变量标记，不携带需要比较或运输的相等证明。 *)

Inductive NewVar {B : Type} (A : Ty B)
  : Ty B → Set
  :=| new_var : NewVar A A.

Arguments new_var {_ _}.

(** Typed de Bruijn variables: an older variable or the newest marker.
    Recursive context structure makes lifting ordinary sum elimination. *)

(** 带类型的 de Bruijn 变量：旧变量或最新标记。递归上下文结构使提升可直接按和
    类型消去。 *)

Fixpoint Var {B : Type} (Γ : Ctx B) (A : Ty B)
  : Set
  := match Γ with
  | ctx_empty => Empty_set
  | ctx_snoc Δ U => Var Δ A + NewVar U A
  end.

(** The most recent variable of an extended context. *)

(** 扩张上下文中的最新变量。 *)

Definition var_zero {B : Type} {Γ : Ctx B} {A : Ty B}
  : Var (Γ ▻ A) A
  := inr new_var.

(** Include an older variable in an extended context. *)

(** 将旧变量嵌入扩张上下文。 *)

Definition var_succ {B : Type} {Γ : Ctx B} {A U : Ty B} (x : Var Γ A)
  : Var (Γ ▻ U) A
  := inl x.

Notation "'𝟘'" := var_zero : stlc_var_scope.
Notation "'↑v' x" := (var_succ x) (at level 35) : stlc_var_scope.

(** Terms indexed by their context and type. Abstraction requires its body
    in the context extended by the input type. Application requires matching
    function and argument types, and variables must belong to the context. *)

(** 以所在上下文和类型索引的项。抽象要求项体位于按输入类型扩张的上下文；
    应用要求函数与实参类型匹配，变量必须属于当前上下文。 *)

Inductive Tm {B : Type}
  : Ctx B → Ty B → Type
  :=| tm_var {Γ A} : Var Γ A → Tm Γ A
    | tm_unit {Γ} : Tm Γ ty_unit
    | tm_pair {Γ A U} : Tm Γ A → Tm Γ U → Tm Γ (ty_prod A U)
    | tm_fst {Γ A U} : Tm Γ (ty_prod A U) → Tm Γ A
    | tm_snd {Γ A U} : Tm Γ (ty_prod A U) → Tm Γ U
    | tm_lam {Γ A U} : Tm (Γ ▻ A) U → Tm Γ (ty_arr A U)
    | tm_app {Γ A U} : Tm Γ (ty_arr A U) → Tm Γ A → Tm Γ U.

Arguments tm_var {_ _ _} _.
Arguments tm_unit {_ _}.
Arguments tm_pair {_ _ _ _} _ _.
Arguments tm_fst {_ _ _ _} _.
Arguments tm_snd {_ _ _ _} _.
Arguments tm_lam {_ _ _ _} _.
Arguments tm_app {_ _ _ _} _ _.
Bind Scope stlc_tm_scope with Tm.
Notation "'#' x" := (tm_var x) (at level 35) : stlc_tm_scope.
Notation "'⋆'" := tm_unit : stlc_tm_scope.
Notation "'⟨' t ',' u '⟩'" := (tm_pair t u) : stlc_tm_scope.
Notation "'π₁' t" := (tm_fst t) (at level 35) : stlc_tm_scope.
Notation "'π₂' t" := (tm_snd t) (at level 35) : stlc_tm_scope.
Notation "'ƛ' t" := (tm_lam t) (at level 35) : stlc_tm_scope.
Infix "·" := tm_app (at level 20, left associativity) : stlc_tm_scope.

(** ** Reading small terms

    [ƛ (# 𝟘)] has type [Tm Γ (A ⇒ A)]: its body returns the just-bound
    input. [⟨# 𝟘, # 𝟘⟩] has type [Tm (∅ ▻ A) (A × A)]: the context has
    one input even though the body uses it twice. Weakening and duplication
    are allowed; this is ordinary STLC, without linear usage restrictions.

    [ƛ (ƛ (# (↑v 𝟘)))] has type [Tm Γ (A ⇒ (U ⇒ A))]. In the inner
    body the newest variable is the [U]-input, so the older position selects
    the [A]-input. Binding positions replace names, while renaming and
    substitution must still account for those positions under each binder.
    Nested function types use explicit parentheses in this notation. *)

(** ** 阅读小型项

    [ƛ (# 𝟘)] 具有类型 [Tm Γ (A ⇒ A)]：项体返回刚绑定的输入。
    [⟨# 𝟘, # 𝟘⟩] 具有类型 [Tm (∅ ▻ A) (A × A)]：虽然项体使用变量两次，
    上下文仍只有一个输入。这里允许弱化与复制，是通常的 STLC，没有线性使用
    限制。

    [ƛ (ƛ (# (↑v 𝟘)))] 具有类型 [Tm Γ (A ⇒ (U ⇒ A))]。在内层项体中，
    最新变量是 [U] 输入，因此旧位置选取 [A] 输入。绑定位置代替变量名，
    但重命名与替换进入每个绑定时仍须调整这些位置。此记法要求嵌套函数类型
    显式加括号。 *)
