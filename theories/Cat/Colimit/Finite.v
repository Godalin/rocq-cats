From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Coproduct.Core
  Cat.Coequalizer
  Cat.Pushout
  Cat.Pullback
  Cat.Limit.Finite.
From Cats Require Import
  Cat.Functor.Core
  Cat.Colimit.Core.

(** * Two Bases for Finite Colimits *)

(** * 有限余极限的两套基础 *)

(** A coequalizer of the two maps into a coproduct gives a pushout,
    by the original product/equalizer construction in the opposite
    category. *)

(** 将进入余积的两条映射余等化可得到推出，
    直接复用反范畴中的原积／等化子构造。 *)

Definition coproduct_coequalizer_pushout {C : Cat}
    `{HC : !HasCoproduct C} {X Y Z E : C}
    {f : Hom Z X} {g : Hom Z Y} {e : Hom (X ⊔ Y) E}
    (HE : is_coequalizer (ι1 ∘ f) (ι2 ∘ g) E e)
  : is_pushout f g E (e ∘ ι1) (e ∘ ι2)
  := product_equalizer_pullback (C := C^op) HE.

(** Select pushouts using the original selected product/equalizer
    pullbacks. The only stored structure is still an opposite
    pullback structure. *)

(** 用原选定积／等化子拉回选择推出；
    唯一存储的结构仍是反范畴拉回结构。 *)

Definition CoproductCoequalizerPushout {C : Cat}
    `{HC : !HasCoproduct C} `{HE : !HasCoequalizer C}
  : HasPushout C
  := {|hasOpPullback := ProductEqualizerPullback|}.

(** Push out the initial arrows to obtain the ordinary coproduct
    property. *)

(** 将始箭头推出得到通常的余积性质。 *)

Definition pushout_coproduct {C : Cat}
    `{HI : !HasInitial C} `{HP : !HasPushout C} {X Y : C}
  : is_coproduct X Y (X ⊔[¡,¡] Y) ιpo1[¡,¡] ιpo2[¡,¡]
  := pullback_product (C := C^op).

(** Select coproducts by the original pullbacks over the opposite
    terminal object. The given initial-object data are retained. *)

(** 通过在反终对象上取原拉回来选择余积；保留给定始对象数据。 *)

Definition PushoutCoproduct {C : Cat}
    `{HI : !HasInitial C} `{HP : !HasPushout C}
  : HasCoproduct C
  := {|hasOpProduct := PullbackProduct|}.

(** A pushout of a copair and a codiagonal gives a coequalizer. This
    is the original pullback-of-diagonal construction read in the
    opposite category. *)

(** 将余配对与余对角推出得到余等化子；
    这就是在反范畴中读取原对角拉回构造。 *)

Definition pushout_coequalizer {C : Cat} `{HC : !HasCoproduct C}
    {X Y E : C} {f g : Hom X Y} {e : Hom Y E} {d : Hom X E}
    (HP : is_pushout ⦗f,g⦘ ⦗(id[X]),(id[X])⦘ E e d)
  : is_coequalizer f g E e
  := pullback_equalizer (C := C^op) HP.

(** Select coequalizers from coproducts and pushouts through the
    original product/pullback equalizer structure. *)

(** 通过原积／拉回等化子结构，从余积和推出选择余等化子。 *)

Definition CoproductPushoutCoequalizer {C : Cat}
    `{HC : !HasCoproduct C} `{HP : !HasPushout C}
  : HasCoequalizer C
  := {|hasOpEqualizer := ProductPullbackEqualizer|}.

(** Initial objects and pushouts suffice; no independently selected
    coproduct structure is needed. *)

(** 始对象和推出已经足够，不需要独立选定的余积结构。 *)

Definition PushoutCoequalizer {C : Cat}
    `{HI : !HasInitial C} `{HP : !HasPushout C}
  : HasCoequalizer C
  := {|hasOpEqualizer := PullbackEqualizer|}.

(** Convert the chosen data through the opposite limit
    constructions above, retaining the given initial object. *)

(** 通过上面的反范畴极限构造转换所选数据，保留给定的始对象。 *)

Theorem finite_colimit_bases (C : Cat)
  : (HasInitial C ∧ HasPushout C)
      ↔ (HasInitial C ∧ HasCoproduct C ∧ HasCoequalizer C).
Proof.
  split.
  - intros [HI HP].
    exact (HI, (PushoutCoproduct, PushoutCoequalizer)).
  - intros [HI [HC HE]].
    exact (HI, CoproductCoequalizerPushout).
Defined.

(** ** Colimits from Coproducts and Coequalizers

    Fix the initial object, binary coproducts and coequalizers.
    Compute limits of the opposite shape in the opposite category. *)

(** ** 由余积和余等化子构造余极限

    固定始对象、二元余积及余等化子，在反范畴中计算反形状的极限。 *)

Section FiniteShapeColimits.
Context {C J : Cat} `{!HasInitial C} `{!HasCoproduct C}
  `{!HasCoequalizer C}.

(** Reverse the finite generating graph of the shape. *)

(** 反转形状的有限生成图。 *)

Definition GeneratedColimits `{!HasFiniteGen J}
  : HasColimitsOfShape C J
  := {|hasOpLimits := GeneratedLimits (HG := OpFiniteGen)|}.

(** Finite object and hom covers give colimits with the original
    opposite finite-limit constructor. Both size levels remain
    explicit in the shape. *)

(** 有限对象与 Hom 覆盖通过原反范畴有限极限构造给出余极限。
    形状保留两个大小层级。 *)

Definition FiniteColimits `{!HasFiniteHomCover J}
  : HasColimitsOfShape C J
  := {|hasOpLimits := FiniteLimits (HJ := OpFiniteHomCover)|}.

(** Choose one finite-shape colimit, inheriting its mediator and
    functor laws. *)

(** 选择单个有限形状余极限，继承其中介及函子定律。 *)

Definition FiniteColimit `{!HasFiniteHomCover J} (D : Fct J C)
  : HasColimit C D
  := @hasColimit J C FiniteColimits D.

End FiniteShapeColimits.

(** ** Colimits from Pushouts

    An initial object and pushouts give the pullback basis in
    the opposite category. No coproduct choice is required. *)

(** ** 由推出构造余极限

    始对象与推出给出反范畴中的拉回基础，无需另选余积。 *)

Section PushoutShapeColimits.
Context {C J : Cat} `{!HasInitial C} `{!HasPushout C}.

(** Initial objects and pushouts also suffice for finitely generated
    shapes, even when cycles generate infinitely many arrows. *)

(** 始对象与推出足以处理有限生成形状，即便环生成无穷多条箭头。 *)

Definition PushoutGeneratedColimits `{!HasFiniteGen J}
  : HasColimitsOfShape C J
  :=
  {|hasOpLimits := PullbackGeneratedLimits (HG := OpFiniteGen)
  |}.

(** Specialize to shapes with finite hom covers. *)

(** 特化到具有有限 Hom 覆盖的形状。 *)

Definition PushoutFiniteColimits `{!HasFiniteHomCover J}
  : HasColimitsOfShape C J
  :=
  {|hasOpLimits := PullbackFiniteLimits (HJ := OpFiniteHomCover)
  |}.

End PushoutShapeColimits.
