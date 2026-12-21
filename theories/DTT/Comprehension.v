From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Pullback
  Cat.Fibration
  Cat.Comprehension
  Cat.Arrow.Core.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback.
From Cats Require Import
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat.

(** * Comprehension from a CwF

    Objects are contexts with a type. Morphisms are commuting squares of their
    display projections, retaining both maps and the commutativity witness.
    Equality compares the maps, not the witness. *)

(** * 由带族范畴构造理解结构

    对象是上下文与类型的配对，态射是显示投影之间的交换方形，保留两条边及交换性
    见证；相等比较映射，不比较见证。 *)

Definition ContextType {C : Cat} (T : Fct (C^op) FamCat)
  := ∃ Γ : @Ob C, Ty T Γ.

(** ** Maps between Context Extensions

    Fix a family-valued presheaf [T] on [C] with chosen context extensions.
    Define commuting maps between extensions, their specified equality, and
    identity and composition. *)

(** ** 上下文扩张之间的映射

    固定 [C] 上具有选定上下文扩张的族值预层 [T]，定义扩张之间的交换映射、指定相等以及恒等和复合。 *)

Section ContextMaps.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** Regard a context projection as an object of the ordinary arrow category.
    The chosen extension and projection are the ones supplied by [HC]. *)

(** 将上下文投影视为普通箭头范畴的对象，扩张与投影均取自给定的 [HC]。 *)

Definition ContextProjectionArrow (X : ContextType T)
  : ArrowOb C
  :=
  {|arrow_dom := X.1 ▹[T] X.2
  ; arrow_cod := X.1
  ; arrow_map := context_proj T X.2
  |}.

(** A context map stores one ordinary commuting square. Its generated view
    exposes the original maps and Type-valued commutativity witness. *)

(** 上下文映射只保存一个普通交换方形，生成的底层视图暴露原映射与 Type 值
    交换性见证。 *)

Minks.Struct ContextMap (X Y : ContextType T)
  extends @ArrowHom C (ContextProjectionArrow X) (ContextProjectionArrow Y).

(** Compare the base and extension arrows of context maps. *)

(** 比较上下文映射的基底箭头与扩张箭头。 *)

Definition ContextMapEq {X Y : ContextType T} (f g : ContextMap X Y)
  := arrow_bottom f ≈ arrow_bottom g ∧ arrow_top f ≈ arrow_top g.

(** [ContextMapEq] is an equivalence relation. *)

(** [ContextMapEq] 是等价关系。 *)

Global Instance ContextMapEq_Equivalence {X Y : ContextType T}
  : Equivalence (@ContextMapEq X Y).
Proof.
  split.
  - intros f. split; reflexivity.
  - intros f g [Hb He]. split; symmetry; assumption.
  - intros f g h [Hb He] [Kb Ke]. split.
    + transitivity (arrow_bottom g); assumption.
    + transitivity (arrow_top g); assumption.
Defined.

(** The identity square between a context extension and itself. *)

(** 上下文扩张到自身的恒等方形。 *)

Definition context_map_id (X : ContextType T)
  : ContextMap X X
  := ContextMapOfArrowHom X X (arrow_id (ContextProjectionArrow X)).

(** Compose the stored squares using ordinary arrow composition. *)

(** 用普通箭头复合来复合所保存的方形。 *)

Definition context_map_comp {X Y Z : ContextType T}
    (g : ContextMap Y Z) (f : ContextMap X Y)
  : ContextMap X Z
  := ContextMapOfArrowHom X Z (arrow_comp g f).

End ContextMaps.

Notation "g '∘Ctx[' T ']' f" := (context_map_comp T g f)
  (at level 40, left associativity, format "g  ∘Ctx[ T ]  f") : cat_scope.

(** ** The Category of Context Types

    Keep [T] and its chosen context extensions fixed. Assemble context types
    and commuting extension maps into a category, with base and extension
    functors and a projection transformation. *)

(** ** 上下文类型范畴

    保持 [T] 及其选定上下文扩张固定，将上下文类型和交换扩张映射组装为范畴，并给出基底函子、扩张函子及投影变换。 *)

Section ContextCategory.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** The category of context-type pairs and commuting display squares. *)

(** 上下文与类型的配对及显示交换方形构成的范畴。 *)

Program Definition ContextTypeCat
  : Cat
  := MakeCat (ContextType T)
    {|CatHomSet X Y := MakeSetC (ContextMap T X Y)
        {|set_equiv := ContextMapEq T
        ; set_equivalence := ContextMapEq_Equivalence T
        |}
    ; cat_id := context_map_id T
    ; cat_comp X Y Z := context_map_comp T
    |}.
Next Obligation.
  intros g g' [Hb He] f f' [Kb Ke]. split; apply comp_proper; assumption.
Defined.
Next Obligation. split; apply comp_id_r. Defined.
Next Obligation. split; apply comp_id_l. Defined.
Next Obligation. split; apply comp_assoc. Defined.

(** Forget a context-type pair to its base context. *)

(** 将上下文与类型的配对忘却为基底上下文。 *)

Program Definition CwFBaseF
  : Fct ContextTypeCat C
  := MakeFct
    {|fobj X := X.1
    ; fmap X Y := arrow_bottom
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g H. exact (fst H). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Send a context-type pair to its context extension. *)

(** 将上下文与类型的配对送到其上下文扩张。 *)

Program Definition CwFExtF
  : Fct ContextTypeCat C
  := MakeFct
    {|fobj X := X.1 ▹[T] X.2
    ; fmap X Y := arrow_top
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g H. exact (snd H). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Context-extension projections form a natural transformation to the base
    functor. *)

(** 上下文扩张投影组成到基底函子的自然变换。 *)

Program Definition CwFProjectionN
  : CwFExtF ⇒ CwFBaseF
  := MakeNat {|nt X := context_proj T X.2|} {|nat_naturality := _|}.
Next Obligation. exact (arrow_comm f). Qed.

End ContextCategory.

(** Substitute the type component of a context-type pair. *)

(** 替换上下文与类型配对中的类型分量。 *)

Definition ReindexContextType {C : Cat} (T : Fct (C^op) FamCat)
    (Y : ContextType T) {Γ : @Ob C} (σ : Hom Γ Y.1)
  : ContextType T
  := (Γ; Y.2[σ]Ty[T]).

Notation "Y '[' σ ']Ctx[' T ']'" := (ReindexContextType T Y σ)
  (at level 1, left associativity, format "Y [ σ ]Ctx[ T ]")
  : cat_scope.

(** ** Comprehension from Context Extensions

    Assume chosen context extensions for [T]. Use substitution pullbacks to
    construct cartesian reindexing and the comprehension structure, then
    characterize cartesian maps. *)

(** ** 由上下文扩张构造理解结构

    假定 [T] 具有选定上下文扩张，用替换拉回构造笛卡尔重索引及理解结构，再刻画笛卡尔映射。 *)

Section ContextComprehension.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** The canonical display square over a context substitution. *)

(** 上下文替换上的标准显示方形。 *)

Program Definition context_type_reindex (Y : ContextType T) {Γ : @Ob C}
    (σ : Hom Γ Y.1)
  : ContextMap T Y[σ]Ctx[T] Y
  := ContextMapOfArrowHom T Y[σ]Ctx[T] Y
    {|ArrowHom_arrowSides :=
      {|arrow_bottom := σ
      ; arrow_top := σ^+[T, Y.2]
      |}
    ; ArrowHom_isArrowHom := {|arrow_comm := _|}
    |}.
Next Obligation. apply context_lift_proj. Defined.

(** A pullback display square is cartesian in the total category. *)

(** 拉回显示方形在全范畴中是笛卡尔态射。 *)

Definition context_map_pullback_cartesian {X Y : ContextType T}
    (f : ContextMap T X Y)
    (HP : is_pullback (arrow_bottom f) (context_proj T Y.2)
      (X.1 ▹[T] X.2) (context_proj T X.2) (arrow_top f))
  : f ⦂ Cart(CwFBaseF T).
Proof.
  intros Z g u H.
  assert (Hcone : arrow_bottom f ∘ (u ∘ context_proj T Z.2) ≈
      context_proj T Y.2 ∘ arrow_top g).
  { rewrite <- comp_assoc, H. symmetry. exact (arrow_comm g). }
  destruct (snd HP (Z.1 ▹[T] Z.2) (u ∘ context_proj T Z.2) (arrow_top g) Hcone)
    as [h [[Hbase Hext] Hunique]].
  pose (k := (ltac:(
    refine (ContextMapOfArrowHom T Z X _);
    unshelve refine {|ArrowHom_arrowSides :=
        {|arrow_top := _
        ; arrow_bottom := _
        |}
      ; ArrowHom_isArrowHom := {|arrow_comm := _|}
      |};
    [exact h | exact u | exact Hbase]) : ContextMap T Z X)).
  exists k. refine {|this := _
                   ; that := _
                   |}.
  - split; [reflexivity | split; assumption].
  - intros l [Hlbase [_ Hlext]]. split; [exact Hlbase |].
    apply Hunique. split.
    + transitivity (arrow_bottom l ∘ context_proj T Z.2).
      * exact (arrow_comm l).
      * rewrite Hlbase. reflexivity.
    + exact Hlext.
Defined.

(** Canonical substitution squares are cartesian for the context-base functor. *)

(** 标准替换方形对上下文基底函子是笛卡尔的。 *)

Definition context_type_reindex_cartesian (Y : ContextType T) {Γ : @Ob C}
    (σ : Hom Γ Y.1)
  : (context_type_reindex Y σ) ⦂ Cart(CwFBaseF T)
  := context_map_pullback_cartesian (context_type_reindex Y σ) (context_lift_pullback T σ Y.2).

(** Enable the chosen lifts explicitly; their base identification is
    reflexive. *)

(** 选定提升须显式启用，其基底识别是自反见证。 *)

Program Definition CwFBaseF_HasCartLift
  : HasCartLift (CwFBaseF T)
  :=
  {|CartLift Y Γ σ := Y[σ]Ctx[T]
  ; cartesian_lift_base Y Γ σ := eq_refl
  ; cartesian_lift Y Γ σ := context_type_reindex Y σ
  |}.
Next Obligation. symmetry. apply comp_id_r. Defined.
Next Obligation. apply context_type_reindex_cartesian. Defined.

(** Any cartesian square is isomorphic to the chosen display pullback. *)

(** 任意笛卡尔方形都同构于选定显示拉回。 *)

Definition cwf_comprehension_universal
  : is_comprehension (CwFProjectionN T).
Proof.
  intros X Y f Hf. pose (σ := arrow_bottom f).
  assert (H : fmap (CwFBaseF T) (context_type_reindex Y σ) ∘ id ≈ fmap (CwFBaseF T) f).
  { apply comp_id_r. }
  pose (k := cartesian_factor (context_type_reindex_cartesian Y σ) f id H).
  assert (Hiso : @is_iso (ContextTypeCat T) _ _ k).
  { apply (cartesian_factor_is_iso Hf (context_type_reindex_cartesian Y σ) id).
    exists id. split; apply comp_id_l. }
  pose proof (cartesian_factor_base (context_type_reindex_cartesian Y σ) f id H) as Hbase.
  pose proof (cartesian_factor_comp (context_type_reindex_cartesian Y σ) f id H) as Hcomp.
  change (arrow_bottom k ≈ id) in Hbase.
  eapply (pullback_iso (C := C) (p1 := context_proj T Y.2[σ]Ty[T])
    (p2 := σ^+[T, Y.2]) (fmap (CwFExtF T) k) (fct_is_iso (CwFExtF T) k Hiso)).
  - transitivity (arrow_bottom k ∘ context_proj T X.2).
    + exact (arrow_comm k).
    + rewrite Hbase, comp_id_l. reflexivity.
  - exact (snd Hcomp).
  - apply context_lift_pullback.
Defined.

(** Chosen context extensions determine a comprehension structure. *)

(** 选定上下文扩张确定理解结构。 *)

Program Definition CwFComprehension
  : Comprehension (CwFBaseF T)
  :=
  {|comprehension_lifts := CwFBaseF_HasCartLift
  ; Comprehension_hasDisplayProjection :=
    {|ExtF := CwFExtF T
    ; projectionN := CwFProjectionN T
    ; comprehension_universal := cwf_comprehension_universal
    |}
  |}.

(** A context map is cartesian exactly when its display square is a pullback. *)

(** 上下文映射是笛卡尔的，当且仅当其显示方形为拉回。 *)

Theorem context_map_cartesian_iff_pullback {X Y : ContextType T}
    (f : ContextMap T X Y)
  : f ⦂ Cart(CwFBaseF T) ↔
    is_pullback (arrow_bottom f) (context_proj T Y.2)
      (X.1 ▹[T] X.2) (context_proj T X.2) (arrow_top f).
Proof.
  split.
  - exact (cwf_comprehension_universal X Y f).
  - apply context_map_pullback_cartesian.
Defined.

End ContextComprehension.

(** ** Full Faithfulness of Comprehension

    Continue with the same [T] and chosen extensions. Recover a context map
    from its underlying arrow square to prove the comprehension functor fully
    faithful. *)

(** ** 理解函子的全忠实性

    继续使用同一 [T] 及选定扩张，从底层箭头方形恢复上下文映射，证明理解函子全忠实。 *)

Section FullComprehension.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** Present the CwF comprehension as a functor to the arrow category. *)

(** 将带族范畴的理解结构表示为到箭头范畴的函子。 *)

Definition CwFComprehensionF
  : Fct (ContextTypeCat T) (Arr C)
  := ComprehensionF (CwFComprehension T).

(** A square between context projections determines a context map. *)

(** 上下文投影间的方形确定上下文映射。 *)

Program Definition context_map_from_arrow {X Y : ContextType T}
    (f : Hom (CwFComprehensionF X) (CwFComprehensionF Y))
  : ContextMap T X Y
  := ContextMapOfArrowHom T X Y f.

(** The CwF comprehension embedding into the arrow category is fully faithful. *)

(** 带族范畴理解结构到箭头范畴的嵌入全忠实。 *)

Theorem cwf_comprehension_fully_faithful
  : is_fully_faithful CwFComprehensionF.
Proof.
  split.
  - intros X Y f. exists (context_map_from_arrow f). split; reflexivity.
  - intros X Y f g [He Hb]. split; assumption.
Defined.

End FullComprehension.
