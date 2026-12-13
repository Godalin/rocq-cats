From Cats Require Export
  Cat.Profunctor.Strength.
From Cats Require Import
  Cat.Core
  Instance.Set.Core
  Instance.Set.Hom
  Instance.Set.Lift.

Local Open Scope prof_scope.

(** * Hom Profunctors and Functorial Reindexing

    The existing Hom bifunctor is a profunctor. Explicit lifting raises
    its carrier and equality levels independently; the declared ambient
    bounds must actually contain the corresponding Hom levels. No object
    size bound or coend existence is required. *)

(** * Hom Profunctor 及函子重索引

    已有 Hom 双函子就是 profunctor。显式提升独立扩大其载体与相等层级；
    所声明环境界必须确实容纳对应 Hom 层级。不要求对象大小界或 coend 存在。 *)

(** Raise the existing Hom functor, without rebuilding its composition laws. *)

(** 提升已有 Hom 函子，不重新证明其复合定律。 *)

Definition HomProf@{u p +} (C : Cat)
  : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  := LiftF ∘F (@HomF C).

(** Evaluate the same raised Hom on two independently supplied functors. *)

(** 在两个独立给定函子上求值同一个提升 Hom。 *)

Definition FctHomProf@{u p +} {C D K : Cat}
    (F : Fct C K) (G : Fct D K)
  : Fct ((C^op) ×C D) (SetCat@{u p _ _})
  := ProfReindex F G (HomProf K).

(** A functor maps represented Hom arrows into the corresponding reindexed
    Hom profunctor. Reuse its respectful Hom map and independent lifting;
    its auxiliary law bounds remain independent of the raised value bounds. *)

(** 函子将表示的 Hom 箭头映到相应重索引 Hom profunctor；复用其尊重 Hom 映射及
    独立提升，辅助定律界与提升值界保持独立。 *)

Program Definition HomProfMapN@{u p a b +} {C D : Cat}
    (F : Fct@{_ _ _ _ a b _ _ _ _} C D)
  : (HomProf C : Fct ((C^op) ×C C) (SetCat@{u p _ _})) ⇒
      (FctHomProf F F)
  := MakeNat
    {|nt XY := MakeFunS_resp
        {|resp_func h :=
            {|lower := fmap F (lower h)
            |}
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros h k E. refine {|lower := _|}.
  exact (@fmap_proper _ _ _ _ (@isFct C D F) _ _ (lower h) (lower k) (lower E)).
Defined.
Next Obligation.
  intros h. refine {|lower := _|}.
  change (fmap F (snd f ∘ lower h ∘ fst f)
    ≈ fmap F (snd f) ∘ fmap F (lower h) ∘ fmap F (fst f)).
  transitivity (fmap F (snd f ∘ lower h) ∘ fmap F (fst f)).
  - exact (@fmap_comp _ _ _ _ (@isFct C D F) _ _ _ (snd f ∘ lower h) (fst f)).
  - apply comp_proper; [|reflexivity].
    exact (@fmap_comp _ _ _ _ (@isFct C D F) _ _ _ (snd f) (lower h)).
Defined.

(** ** Hom Action in the Declared Bounds

    Fix a category and ambient bounds for its Hom carriers and equality
    witnesses. The three actions are ordinary pre/postcomposition of arrows;
    keep lifting explicit rather than asserting a resizing principle. *)

(** ** 声明大小界内的 Hom 作用

    固定范畴及容纳 Hom 载体／相等见证的环境界。三个作用就是通常的箭头预合成
    和后合成；保持显式提升，不宣称 resizing 原则。 *)

Section HomActions.
Universes u p.
Context (C : Cat).
Let H
  : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  := HomProf C.

(** Two-sided action postcomposes and precomposes the represented arrow. *)

(** 双侧作用在所表示箭头之后及之前复合。 *)

Lemma hom_prof_dimap {X X' Y Y' : C}
    (f : Hom X' X) (g : Hom Y Y') (h : H (X,Y))
  : lower (dimap[H; f; g] h) ≈ g ∘ lower h ∘ f.
Proof. reflexivity. Defined.

(** The input action is precomposition. *)

(** 输入作用是预合成。 *)

Lemma hom_prof_lmap {X X' Y : C}
    (f : Hom X' X) (h : H (X,Y))
  : lower (lmap[H; f] h) ≈ lower h ∘ f.
Proof.
  change ((@Cat.Core.id C Y) ∘ lower h ∘ f ≈ lower h ∘ f).
  rewrite comp_id_l. reflexivity.
Defined.

(** The output action is postcomposition. *)

(** 输出作用是后合成。 *)

Lemma hom_prof_rmap {X Y Y' : C}
    (g : Hom Y Y') (h : H (X,Y))
  : lower (rmap[H; g] h) ≈ g ∘ lower h.
Proof.
  change (g ∘ lower h ∘ (@Cat.Core.id C X) ≈ g ∘ lower h).
  rewrite comp_id_r. reflexivity.
Defined.

End HomActions.

(** *** Hom Strength in Its Actual Bounds

    Fix a monoidal category and value bounds containing its actual Hom
    carrier and equality levels independently. There is no bound on its
    object index and no symmetry or cartesian assumption. *)

(** *** 实际大小界内的 Hom 强度

    固定幺半范畴及独立容纳其真实 Hom 载体／相等层级的值界，不限制对象指标大小，
    也不要求对称性或笛卡尔结构。 *)

Section HomStrength.
Local Open Scope monoidal_scope.
Local Open Scope ob_scope.
Universes o h e s u p.
Context {C : Cat@{o h e s s}} (MC : HasMonoidal C).
Let H
  : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  := HomProf C.

(** The original Hom map of the original left-context functor supplies
    naturality in both input and output, without reproving those squares.
    Explicit lifted components keep value bounds separate from the context
    functor's auxiliary respectfulness bounds. *)

(** 原左上下文函子的原 Hom 映射提供输入／输出自然性，不重新证明这些方块。
    显式提升分量让值界与上下文函子的辅助尊重性层级保持分离。 *)

Program Definition HomProfStrengthN (Z : C)
  : H ⇒ ProfContext (MC := MC) H Z
  := MakeNat
    {|nt XY := MakeFunS_resp
        {|resp_func h :=
            {|lower := fmap (@TensorAtLF C _ Z) (lower h)
            |}
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros f g E. refine {|lower := _|}.
  exact (@fmap_proper _ _ _ _ (@isFct C C (@TensorAtLF C _ Z))
    _ _ (lower f) (lower g) (lower E)).
Defined.
Next Obligation.
  intros h. refine {|lower := _|}.
  exact (lower (nat_naturality
    (HomProfMapN (@TensorAtLF C _ Z)) f h)).
Defined.

(** Choose the Hom strength explicitly; importing this module does not
    register a chosen model instance. Coherence is inherited from the base. *)

(** 显式选取 Hom 强度；导入本模块不注册选定模型实例。相干性继承自基范畴。 *)

Program Definition HomProfStrength
  : HasProfStrength (MC := MC) H
  :=
  {|prof_strengthN Z := HomProfStrengthN Z
  |}.
Next Obligation.
  intros k. refine {|lower := _|}.
  change (id[W ⊗ Y] ∘ fmap (@TensorAtLF C _ W) (lower k) ∘
      (h ⊗ id[X]) ≈
    (h ⊗ id[Y]) ∘ fmap (@TensorAtLF C _ Z) (lower k) ∘
      id[Z ⊗ X]).
  unfold tensor_map. rewrite comp_id_l, comp_id_r, !tensor_sequence_right.
  symmetry. apply tensor_interchange.
Defined.
Next Obligation.
  intros k. refine {|lower := _|}.
  change (λ[Y] ∘ fmap (@TensorAtLF C _ 𝐈) (lower k) ∘
      id[𝐈 ⊗ X] ≈ id[Y] ∘ lower k ∘ λ[X]).
  rewrite comp_id_l, comp_id_r.
  exact (tensor_unitor_l_natural (lower k)).
Defined.
Next Obligation.
  intros k. refine {|lower := _|}.
  change (id[Z ⊗ (W ⊗ Y)] ∘
      fmap (@TensorAtLF C _ Z)
        (fmap (@TensorAtLF C _ W) (lower k)) ∘ α[Z; W; X] ≈
    α[Z; W; Y] ∘ fmap (@TensorAtLF C _ (Z ⊗ W)) (lower k) ∘
      id[(Z ⊗ W) ⊗ X]).
  rewrite comp_id_l, comp_id_r.
  symmetry. exact (tensor_assoc_natural_r Z W (lower k)).
Defined.

(** The transparent action is exactly the original left-context arrow map. *)

(** 透明作用恰为原左上下文箭头映射。 *)

Lemma hom_prof_strength (Z : C) {X Y : C} (h : H (X,Y))
  : lower ((prof_strength (S := HomProfStrength) Z) h) ≈
      fmap (@TensorAtLF C _ Z) (lower h).
Proof. reflexivity. Defined.

End HomStrength.

(** ** Hom between Two Functor Images

    Fix two functors with the same target, retaining independent source
    categories and the target's actual Hom bounds. Reindex the already
    constructed profunctor; its action maps both ordinary boundary arrows. *)

(** ** 两个函子像之间的 Hom

    固定两个同目标函子，保持来源范畴独立，并使用目标的真实 Hom 界。对已构造
    profunctor 重索引，其作用映射两条通常边界箭头。 *)

Section FunctorHomAction.
Universes u p.
Context {C D K : Cat} (F : Fct C K) (G : Fct D K).
Let H
  : Fct ((C^op) ×C D) (SetCat@{u p _ _})
  := FctHomProf F G.

(** Dimap on computation Hom values uses exactly the functor images of
    input/output maps, followed by the original composition in the target. *)

(** 计算 Hom 值上的 dimap 恰好使用输入／输出映射的函子像，再使用原目标复合。 *)

Lemma fct_hom_prof_dimap {X X' : C} {Y Y' : D}
    (f : Hom X' X) (g : Hom Y Y') (h : H (X,Y))
  : lower (dimap[H; f; g] h) ≈ fmap G g ∘ lower h ∘ fmap F f.
Proof. reflexivity. Defined.

End FunctorHomAction.
