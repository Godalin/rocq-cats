From Cats Require Export
  Cat.Computational.Arrow.Static
  Instance.Set.Arrow.
From Cats Require Import
  Cat.Natural
  Instance.Set.Core
  Instance.Set.CCC
  Instance.Set.Terminal
  Instance.Set.Product
  Instance.Set.Exponential.
Import Cats.Cat.Exponential.Core.
Local Open Scope computation_scope.

(** * Static Computations Interpreted in the Original Arrow

    Work in the existing closed setoid model at a common carrier/equality
    level. Fix any cartesian Arrow with a computation category of independent
    object size. Extract its Applicative, form the static computation category,
    and interpret it back through the generic evaluation construction.
    Pure arrows, sequencing and ordinary context are preserved. No inverse,
    faithfulness or reconstruction claim is made. *)

(** * 在原 Arrow 中解释静态计算

    使用载体／相等共用层级的已有闭广集模型，固定计算范畴对象大小独立的任意
    笛卡尔 Arrow。抽取其 Applicative，组成静态计算范畴，再经一般求值构造
    解释回原 Arrow。保持纯箭头、顺序及通常上下文；此处不给出逆、忠实性或
    重建结论。 *)

Section StaticInterpretation.
Universe u.
Let C
  : Cat
  := SetCat@{u u _ _}.
Local Existing Instance SetCat_HasCC.
Context (K : Cat)
    (A : @Arrow C K
      (@CartHasMonoidal C SetCat_HasTerminal SetCat_HasProduct)).

(** Evaluate the outer singleton argument, then reuse generic global-
    function interpretation. *)

(** 求值外层单元素参数，再复用一般全局函数解释。 *)

Definition static_interpret {X Y : @Ob C}
    (f : (@Hom (StaticCat (ArrowA K A))) X Y)
  : Hom (A X) (A Y)
  := arrow_static_eval A (f tt).

(** Interpretation respects the original static hom-setoid equality. *)

(** 解释保持原静态 Hom 广集相等。 *)

Global Instance static_interpret_proper {X Y : @Ob C}
  : Proper (HomEq ==> HomEq) (@static_interpret X Y).
Proof.
  intros f g H.
  exact (@arrow_static_eval_proper C K SetCat_HasCC A X Y
    (f tt) (g tt) (H tt)).
Qed.

(** Interpreting a static pure arrow gives the original pure inclusion. *)

(** 解释静态纯箭头，得到原有纯嵌入。 *)

Lemma static_interpret_arr {X Y : @Ob C} (f : Hom X Y)
  : static_interpret (static_arr (ArrowA K A) f) ≈ arr[A; f].
Proof.
  unfold static_interpret. etransitivity; [| exact (arrow_static_eval_pure A f)].
  unfold arrow_static_eval, arrow_global_context.
  apply comp_proper; [reflexivity |]. apply comp_proper; [| reflexivity].
  apply arrow_second_proper.
  apply (@fmap_proper _ _ _ _ (@isFct C K A) UnitS (Y ^ X)%ob). intros [].
  intros x. reflexivity.
Qed.

(** Interpretation preserves execution-order composition in designated Hom
    equality. *)

(** 解释在指定 Hom 相等下保持按执行次序的复合。 *)

Lemma static_interpret_comp {X Y Z : @Ob C}
    (g : (@Hom (StaticCat (ArrowA K A))) Y Z)
    (f : (@Hom (StaticCat (ArrowA K A))) X Y)
  : static_interpret (g ∘ˢ[ArrowA K A] f) ≈
      static_interpret g ∘ static_interpret f.
Proof.
  change (arrow_static_eval A
    (arr[A; internal_then X Y Z] ∘ (f tt &&&[A] g tt)) ≈
      arrow_static_eval A (g tt) ∘ arrow_static_eval A (f tt)).
  exact (arrow_static_eval_comp A (f tt) (g tt)).
Qed.

(** Interpretation preserves the same selected left-context action. *)

(** 解释保持同一组选定左上下文作用。 *)

Lemma static_interpret_context {X Y : @Ob C} (W : @Ob C)
    (f : (@Hom (StaticCat (ArrowA K A))) X Y)
  : static_interpret (static_context (ArrowA K A) W f) ≈
      context[A; W; static_interpret f].
Proof.
  change (arrow_static_eval A
    (arr[A; internal_context W X Y] ∘ f tt) ≈
      context[A; W; arrow_static_eval A (f tt)]).
  exact (arrow_static_eval_context A W (f tt)).
Qed.

(** Check the functor laws for the pinned object and arrow maps first.
    This avoids [Program] inserting transports between the same selected
    terminal and product data while elaborating the record. *)

(** 先对固定的对象与箭头映射检查函子律，避免 [Program] 在细化记录时
    在同一组选定终对象和积数据之间插入运输。 *)

Local Lemma static_interpret_is_fct
  : @IsFct (StaticCat (ArrowA K A)) K (λ X, A X) (@static_interpret).
Proof.
  constructor.
  - exact (@static_interpret_proper).
  - intro X.
    change (static_interpret
      (static_arr (ArrowA K A) (id_resp (X := X))) ≈ id[A X]).
    rewrite static_interpret_arr. exact (@fmap_id _ _ _ _ (@isFct C K A) X).
  - intros X Y Z f g. exact (static_interpret_comp f g).
Qed.

(** The comparison functor uses the original pure object map and the
    transparent interpretation of arrows. *)

(** 比较函子使用原纯对象映射及透明的箭头解释。 *)

Definition StaticInterpretF
  : Fct (StaticCat (ArrowA K A)) K
  :=
  {|fobj := λ X : @Ob (StaticCat (ArrowA K A)), A X
  ; fmap := @static_interpret
  ; isFct := static_interpret_is_fct
  |}.

(** The identity components are natural by preservation of pure arrows. *)

(** 恒等分量的自然性来自纯箭头的保持性。 *)

Local Lemma static_interpret_pure_naturality
    (X Y : @Ob C) (f : @Hom C X Y)
  : id[A Y] ∘ static_interpret (static_arr (ArrowA K A) f)
    ≈ arr[A; f] ∘ id[A X].
Proof.
  rewrite comp_id_l, comp_id_r. apply static_interpret_arr.
Qed.

(** Interpreting the static pure inclusion compares naturally with
    the original pure functor through identity components. *)

(** 解释静态纯嵌入，以恒等分量自然比较原来的纯函子。 *)

Definition StaticInterpretPureN
  : (StaticInterpretF ∘F StaticPureF (ArrowA K A)) ⇒ A.
Proof.
  unshelve refine
    {|nt := _
    ; nat_naturality := _
    |}.
  - intro X. exact (id[A X]).
  - exact static_interpret_pure_naturality.
Defined.

(** Identity inverse components give the pure-inclusion natural isomorphism. *)

(** 恒等逆分量给出纯嵌入的自然同构。 *)

Definition StaticInterpretPureIso
  : (StaticInterpretF ∘F StaticPureF (ArrowA K A)) ≅N A.
Proof.
  exists StaticInterpretPureN. intro X. exists id. split; apply comp_id_l.
Defined.

End StaticInterpretation.
