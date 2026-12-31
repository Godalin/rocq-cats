From Cats Require Export
  STLC.Set
  Cat.Core.
From Cats Require Import
  Cat.Terminal
  Cat.Functor.Core.

(** * The Syntactic Category of Contexts

    Arrows are simultaneous substitutions in the direction of context maps.
    Their specified equality is pointwise beta/eta equality. *)

(** * 上下文的语法范畴

    箭头为与上下文映射同向的同时替换，指定相等为逐点 βη 相等。 *)

(** ** Why a substitution is a categorical arrow

    An arrow [Δ → Γ] consists of all the [Γ]-components built using inputs
    from [Δ]. Identity returns each variable itself. Composition substitutes
    one list of components into another, so its direction agrees with
    [sub_comp]. The raw identity and associativity laws already prove the
    category laws after embedding structural equality into beta/eta equality.

    Hom equality compares every assigned term by [SubTmEq]. In particular,
    category laws do not assert equality of substitution functions. The
    empty context is terminal because a map into it requests no components;
    all such maps agree pointwise. The resulting terminal structure is an
    explicit value, so importing the module does not globally choose it. *)

(** ** 为什么替换就是范畴箭头

    箭头 [Δ → Γ] 由全部 [Γ] 分量组成，每个分量使用 [Δ] 的输入构造。
    恒等返回变量自身，复合把一组分量代入另一组，因此方向与 [sub_comp]
    一致。把结构相等嵌入 βη 相等后，原始单位律和结合律已足以证明范畴律。

    Hom 相等通过 [SubTmEq] 逐项比较赋值。特别地，范畴律并不断言替换函数
    相等。空上下文是终对象，因为指向它的映射不请求任何分量，所有映射都
    逐点相等。得到的终对象结构是显式值，导入模块不会全局选定它。 *)

(** Composition and its laws reuse the substitution algebra. The levels obey
    [b <= e <= l]; pointwise application of properness keeps its auxiliary
    law level from identifying with the equality witness level. *)

(** 复合及其定律复用替换代数，层级满足 [b <= e <= l]；逐点应用保相等证明，
    避免将其辅助定律层级与相等见证层级合并。 *)

Program Definition CtxCat@{b e l +} (B : Type@{b})
  : Cat@{b b e l l}
  := MakeCat (Ctx B)
    {|CatHomSet := SubS@{b e}
    ; cat_id _ := sub_id
    ; cat_comp _ _ _ := sub_comp
    ; cat_comp_proper _ _ _ σ σ' H τ τ' K A x
        := sub_comp_tm_proper@{b e l} σ σ' H τ τ' K A x
    |}.
Next Obligation.
  apply sub_tm_eq_of_eq@{b e b b}. apply sub_comp_id_r.
Defined.
Next Obligation.
  apply sub_tm_eq_of_eq@{b e b b}. apply sub_comp_id_l.
Defined.
Next Obligation.
  apply sub_tm_eq_of_eq@{b e b b}. apply sub_comp_assoc.
Defined.

(** The empty context is terminal: it has no variables to assign. This chosen
    structure must be enabled explicitly. *)

(** 空上下文没有待赋值变量，因此是终对象；该选定结构须显式启用。 *)

Program Definition CtxCat_HasTerminal@{b e l +} (B : Type@{b})
  : HasTerminal (CtxCat@{b e l} B)
  :=
  {|Term := ctx_empty
  |}.
Next Obligation.
  intros Γ. exists sub_empty.
  refine {|this := I
         ; that := _
         |}.
  intros σ _. apply sub_tm_eq_of_eq@{b e b b}. apply sub_empty_unique.
Defined.

(** * Contexts as Renaming Worlds

    A world records the available typed variables. An arrow from [Δ] to [Γ]
    assigns each variable requested by [Γ] a variable available in [Δ],
    following the existing context-map orientation. Thus the weakening arrow
    goes from [Γ ▻ A] to [Γ], although its action on syntax goes the other way.

    Arbitrary type-preserving renamings include exchange and identification
    of variables. There may be different parallel arrows; this category is
    not merely a preorder of context extensions. Hom equality compares the
    assignments pointwise, never their functions or equality witnesses.

    This world category differs from [CtxCat], whose arrows are arbitrary
    substitutions compared by beta/eta equality. Variable substitution gives
    a functor between them, but we do not assert it is faithful: at unit type
    beta/eta equality identifies terms from different variable positions. *)

(** * 将上下文视为重命名世界

    世界记录可用的带类型变量。从 [Δ] 到 [Γ] 的箭头为 [Γ] 所需的每个变量
    指定 [Δ] 中的一个变量，遵循既有上下文映射方向。因此，弱化箭头从
    [Γ ▻ A] 指向 [Γ]，虽然它在语法上的作用朝相反方向。

    任意保类型重命名包含变量交换与识别。同一对对象间可以存在不同箭头，
    因而此范畴不只是上下文扩张的预序。Hom 相等逐点比较赋值，从不比较函数
    或相等见证本身。

    世界范畴不同于 [CtxCat]：后者的箭头为任意替换，按 βη 相等比较。变量
    替换给出两者之间的函子，但这里不断言其忠实性：单位类型处的 βη 相等会
    识别来自不同变量位置的项。 *)

Local Open Scope stlc_ren_scope.

(** Renaming assignments as a setoid with pointwise structural equality.
    The carrier and equality-witness levels remain independently bounded. *)

(** 以逐点结构相等比较重命名赋值的广集。载体与相等见证层级保留独立界限。 *)

Program Definition RenS@{b r +} {B : Type@{b}} (Δ Γ : Ctx B)
  : SetC@{b r}
  := MakeSetC (Ren Δ Γ)
    {|set_equiv := @RenEq B Δ Γ
    |}.

(** The category laws are precisely the existing renaming laws. Auxiliary
    law bounds do not identify hom-equality evidence with the carrier. *)

(** 范畴律恰为既有重命名定律；定律的辅助界限不将 Hom 相等见证与载体合并。 *)

Program Definition RenamingCat@{b r l +} (B : Type@{b})
  : Cat@{b b r l l}
  := MakeCat (Ctx B)
    {|CatHomSet := RenS@{b r}
    ; cat_id _ := ren_id
    ; cat_comp _ _ _ := ren_comp
    ; cat_comp_proper _ _ _ ρ ρ' h τ τ' k A x
        := ren_comp_proper ρ ρ' h τ τ' k A x
    |}.
Next Obligation. apply ren_comp_id_r. Defined.
Next Obligation. apply ren_comp_id_l. Defined.
Next Obligation. apply ren_comp_assoc. Defined.

(** Interpret a renaming as simultaneous substitution of variables. Source
    hom equality and target beta/eta evidence have separate size bounds. *)

(** 将重命名解释为变量的同时替换。源 Hom 相等与目标 βη 见证具有独立大小界限。 *)

Program Definition RenamingToContextF@{b r e l +} (B : Type@{b})
  : Fct (RenamingCat B : Cat@{b b r l l}) (CtxCat@{b e l} B)
  := MakeFct
    {|fobj Γ := Γ
    ; fmap _ _ ρ := RenSub ρ
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros ρ τ h A x. apply tm_eq_of_eq.
  change (tm_var (ρ A x) = tm_var (τ A x)). now rewrite (h A x).
Qed.
Next Obligation. intros A x. apply tm_eq_refl. Qed.
Next Obligation. intros A x. apply tm_eq_refl. Qed.
