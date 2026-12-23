From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Monoidal.Bifct.
From Cats.Set.Category Require Import Core.
From Cats Require Export
  Cat.Day.Coherence.

Local Open Scope monoidal_scope.

(** * The Day Monoidal Category *)

(** * Day 幺半范畴 *)

(** ** Tensor and associativity components

    A uniform convolution family supplies the tensor and its interchange.
    A base associator is needed only for the lifted associativity. *)

(** ** 张量与结合性组件

    统一的卷积族给出张量及其交换律。仅在提升结合性时才需要基结合子。 *)

Section DayTensorComponents.
Universes u p.
Context {C : Cat}
  `{BC : !HasBinoidal C} `{IM : !@IsMagmoidal C BC}
  `{HD : !HasDayFamily (tensorF (C := C))}.

(** The chosen Day bifunctor determines the two tensor actions. *)

(** 选定的 Day 双函子决定两侧张量作用。 *)

Global Instance Day_HasBinoidal
  : HasBinoidal (FctCat C (SetCat@{u p _ _}))
  := Bifct_HasBinoidal (DayTensorF tensorF).

Context `{AC : !@HasTensorAssoc C BC}.

(** The lifted associator uses exactly this tensor and the Day pentagon. *)

(** 提升的结合子沿用此张量及 Day 五边形。 *)

Global Instance Day_HasTensorAssoc
  : HasTensorAssoc (FctCat C (SetCat@{u p _ _}))
  := Bifct_HasTensorAssoc (DayTensorF tensorF)
      (DayAssociatorFct TensorAssocIsoN)
      (λ F G H K, day_pentagon tensorF TensorAssocIsoN tensor_pentagon F G H K).

End DayTensorComponents.

(** ** Unit and triangle components

    The Day unitors require only the selected base unitors and a uniform
    convolution family. The triangle then relates these unitors to the
    separately constructed Day associator. *)

(** ** 单位与三角形组件

    Day 单位子仅需选定的基单位子和统一卷积族。三角形再将这些单位子与独立构造的
    Day 结合子联系起来。 *)

Section DayUnitComponents.
Universes u p.
Context {C : Cat}
  `{BC : !HasBinoidal C} `{IM : !@IsMagmoidal C BC}
  `{HD : !HasDayFamily (tensorF (C := C))}
  `{UC : !@HasTensorUnitors C BC}.

(** The representable unit and both lifted unitors use the chosen Day tensor. *)

(** 可表单位及提升后的左右单位子沿用选定的 Day 张量。 *)

Global Instance Day_HasTensorUnitors
  : HasTensorUnitors (FctCat C (SetCat@{u p _ _}))
  := Bifct_HasTensorUnitors (DayTensorF tensorF) (DayUnitF 𝐈)
      (DayUnitorLFctIsoN TensorUnitorLIsoN)
      (DayUnitorRFctIsoN TensorUnitorRIsoN).

Context `{AC : !@HasTensorAssoc C BC}
  `{IP : !@IsPremonoidal C BC AC UC}.

(** The triangle connects precisely the given Day associator and unitors.
    Minks assembles the complete monoidal interface from the components. *)

(** 三角形恰好连接给定的 Day 结合子和单位子。Minks 从各组件装配完整幺半接口。 *)

Global Program Instance Day_IsPremonoidal
  : IsPremonoidal (FctCat C (SetCat@{u p _ _}))
  := {|tensor_triangle := _|}.
Next Obligation.
  exact (day_triangle tensorF TensorAssocIsoN TensorUnitorLIsoN
    TensorUnitorRIsoN tensor_map_triangle X Y).
Qed.

End DayUnitComponents.

(** ** Comparison with the convolution bifunctor

    The comparison needs no associator or unitors. Its identity components
    retain the chosen coends. *)

(** ** 与卷积双函子的比较

    此比较不需结合子或单位子。恒等分量保留选定的 coend。 *)

Section DayTensorComparison.
Universes u p.
Context {C : Cat}
  `{BC : !HasBinoidal C} `{IM : !@IsMagmoidal C BC}
  `{HD : !HasDayFamily (tensorF (C := C))}.

(** The reconstructed tensor action agrees with the convolution maps. *)

(** 重建的张量作用与卷积映射相等。 *)

Lemma day_monoidal_map
    {F F' G G' : FctCat C (SetCat@{u p _ _})}
    (α : Hom F F') (β : Hom G G')
  : tensor_map α β
    ≈N DayMapN tensorF α β.
Proof. exact (bifct_sequence (DayTensorF tensorF) α β). Qed.

(** Identity components compare the reconstructed and supplied tensors. *)

(** 恒等分量比较重建的张量与给定的卷积张量。 *)

Definition DayTensorIso
  : tensorF ≅N DayTensorF tensorF
  := BifctTensorIso (DayTensorF tensorF).

End DayTensorComparison.
