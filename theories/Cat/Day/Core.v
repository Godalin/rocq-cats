From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural
  Cat.Coend.Core
  Instance.Set.Core
  Instance.Set.Hom
  Instance.Set.Lift
  Instance.Set.Product.

(** * Covariant Day Convolution *)

(** * 协变 Day 卷积 *)

(** At this stage only a binary functor [T] is required. A monoidal
    category supplies its tensor bifunctor later; its unit, associator and
    strength are not needed to form the pointwise convolution. Hom values
    are raised explicitly to the common target setoid universes. *)

(** 此阶段只需二元函子 [T]。幺半范畴稍后提供其张量双函子；构造逐点卷积
    不需要单位、结合子或强度。Hom 值显式提升到共同的目标广集宇宙。 *)

Definition DayHomF@{u p +} {C : Cat} (T : Fct (C ×C C) C)
    (Z : C)
  : Fct ((C ×C C)^op) (SetCat@{u p _ _})
  := (LiftF ∘F Hom(-, Z)) ∘F (T^opF).

(** External products evaluate the two input functors independently. *)

(** 外积独立求值两个输入函子。 *)

Definition DayValuesF@{u p +} {C : Cat}
    (F G : Fct C (SetCat@{u p _ _}))
  : Fct (C ×C C) SetCat
  := PointwiseProductF
      (F ∘F π1F C C) (G ∘F π2F C C).

(** The contravariant coordinate contributes [Hom (T (X,Y)) Z]; the
    covariant coordinate contributes [F X] and [G Y]. Functoriality is
    inherited from Hom, composition and pointwise products. *)

(** 逆变坐标贡献 [Hom (T (X,Y)) Z]，协变坐标贡献 [F X] 和 [G Y]。
    函子性由 Hom、复合及逐点积继承。 *)

Definition DayKernel@{u p +} {C : Cat} (T : Fct (C ×C C) C)
    (F G : Fct C (SetCat@{u p _ _})) (Z : C)
  : Fct (((C ×C C)^op) ×C (C ×C C)) SetCat
  := PointwiseProductF
      (DayHomF T Z ∘F π1F ((C ×C C)^op) (C ×C C))
      (DayValuesF F G ∘F π2F ((C ×C C)^op) (C ×C C)).

(** ** Target and Input Parameters

    Fix the binary functor and two setoid-valued functors. Target arrows
    postcompose the Hom coordinate; input transformations act only on
    their own value coordinates. *)

(** ** 目标及输入参数

    固定二元函子及两个广集值函子。目标箭头在 Hom 坐标后合成；输入自然变换
    只作用于各自的值坐标。 *)

Section KernelMaps.
Universes u p.
Context {C : Cat} (T : Fct (C ×C C) C).
Context {F G : Fct C (SetCat@{u p _ _})}.

(** Postcomposition in the Hom weight changes the output parameter. *)

(** Hom 权重中的后合成改变输出参数。 *)

Definition DayPostN {Z Z' : C} (f : Hom Z Z')
  : DayKernel T F G Z ⇒ DayKernel T F G Z'
  := PointwiseProductN
      (((LiftF ∘Nl (f _*N)) ∘Nr (T^opF))
        ∘Nr π1F ((C ×C C)^op) (C ×C C)) IdN.

(** Equal target arrows induce equal kernel transformations. *)

(** 相等目标箭头诱导相等的核自然变换。 *)

Global Instance day_post_proper {Z Z' : C}
  : Proper (@HomEq C Z Z' ==> NatEq) (@DayPostN Z Z').
Proof.
  intros f g H [[X Y] [X' Y']] [h [x y]].
  split; [exact {|lower := comp_proper _ _ H _ _ (reflexivity _)|} |
    split; reflexivity].
Qed.

(** Identity postcomposition leaves the kernel unchanged. *)

(** 恒等后合成保持核不变。 *)

Lemma day_post_id (Z : C)
  : DayPostN (id[Z]) ≈N IdN.
Proof.
  intros [[X Y] [X' Y']] [h [x y]].
  split; [exact {|lower := comp_id_l (lower h)|} | split; reflexivity].
Qed.

(** Successive target changes compose by ordinary vertical composition. *)

(** 连续目标变换按通常的垂直复合合成。 *)

Lemma day_post_comp {Z Z' Z'' : C}
    (g : Hom Z' Z'') (f : Hom Z Z')
  : DayPostN (g ∘ f) ≈N (DayPostN g ∘Nv DayPostN f).
Proof.
  intros [[X Y] [X' Y']] [h [x y]].
  split; [exact {|lower := comp_assoc g f (lower h)|} |
    split; reflexivity].
Qed.

End KernelMaps.

(** Only the coends of this particular kernel family are selected. There
    is no global completeness assumption or fixed-size self-indexing claim. *)

(** 只为这一特定核族选择 coend，没有全局余完备假设或固定大小自索引的断言。 *)

Minks.Mixin HasDay@{u p +} {C : Cat} (T : Fct (C ×C C) C)
    (F G : Fct C (SetCat@{u p _ _}))
  :=
  { hasDayCoend (Z : C)
      :: HasCoend (SetCat@{u p _ _}) (DayKernel T F G Z)
  }.

(** For a fixed tensor, choose a Day convolution for every pair of
    setoid-valued functors at the given levels. The projection supplies the
    stored choice for each pair; it is not a global existence assertion. *)

(** 固定张量，在给定宇宙层级为每对广集值函子选定 Day 卷积。投影提供
    每对函子所存的选择，并不宣称卷积总是存在。 *)

Minks.Mixin HasDayFamily@{u p +} {C : Cat}
  (T : Fct (C ×C C) C)
  :=
  { hasDay (F G : Fct C (SetCat@{u p _ _}))
    :: HasDay T F G
  }.

(** ** Convolution with Chosen Pointwise Coends

    Assume the indicated coends for [F] and [G]. Their existing natural
    transformation action assembles the covariant output functor. *)

(** ** 具有选定逐点 coend 的卷积

    假定 [F] 和 [G] 所需的 coend，利用已有的自然变换作用组装协变输出函子。 *)

Section ChosenDay.
Universes u p.
Context {C : Cat} (T : Fct (C ×C C) C).
Context (F G : Fct C (SetCat@{u p _ _})) `{HD : !HasDay T F G}.

(** Day convolution is the coend of its Hom-weighted kernel. *)

(** Day 卷积是其 Hom 加权核的 coend。 *)

Program Definition DayF
  : Fct C (SetCat@{u p _ _})
  := MakeFct
    {|fobj Z := coend[DayKernel T F G Z]
    ; fmap Z Z' f := coend_map (DayPostN T f)
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros f g H x. rewrite H. reflexivity.
Qed.
Next Obligation.
  transitivity (coend_map (IdN (F := DayKernel T F G X))).
  - apply (@coend_map_proper (C ×C C) SetCat). apply day_post_id.
  - apply (@coend_map_id (C ×C C) SetCat).
Qed.
Next Obligation.
  transitivity (coend_map (DayPostN T f ∘Nv DayPostN T g)).
  - apply (@coend_map_proper (C ×C C) SetCat). apply day_post_comp.
  - apply (@coend_map_comp (C ×C C) SetCat).
Qed.

End ChosenDay.
