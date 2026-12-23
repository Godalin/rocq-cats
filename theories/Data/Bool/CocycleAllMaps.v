From Cats Require Export Data.Bool.CocycleClassComposition.
From Cats.Set.Simplicial Require Export Cocycle.MapRecovery.
From Cats.Set Require Import
  Subset.

Local Open Scope algebra_scope.

(** * All Actual Self-Maps of the Boolean Cocycle Model

    General recovery now proves that every actual self-map belongs to the
    previously classified coefficient-saturated image. The resulting
    Boolean classification therefore covers the entire generated self-map
    setoid, while keeping every original representative. *)

(** * Boolean Cocycle 模型的全部实际自映射

    一般恢复定理现在证明每个实际自映射都属于已分类的系数饱和像。因此 Boolean
    分类覆盖整个生成自映射广集，并保留每个原始代表。 *)

(** Retain the given map and its explicitly recovered inducing functor. *)

(** 保留给定映射及其显式恢复的诱导函子。 *)

Program Definition bool_cocycle_as_coefficient_class_resp
  : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel →r BoolCoefficientMapClassS
  := MakeFunS_resp
    {|resp_func f :=
        (f; (CocycleRecoveredF (M := BoolS_Monoid) (N := BoolS_Monoid) f; _))
    |}.
Next Obligation. apply cocycle_homotopy_map_eq. apply cocycle_map_recovery_η. Qed.
Next Obligation. intros f g E. exact E. Qed.

(** Evaluate the existing sphere invariant on an arbitrary self-map. *)

(** 对任意自映射求已有球面不变量。 *)

Definition bool_cocycle_all_map_value_resp
  : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel →r BoolS
  := cocycle_homotopy_evaluation_resp (M := BoolS_Monoid)
      (two_cocycle_simplex_unit 0) bool_cocycle_sphere.

(** Forget the retained membership of the two previously selected representatives. *)

(** 忘却此前两个选定代表的隶属见证。 *)

Definition bool_cocycle_all_map_repr_resp
  : BoolS →r CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel
  := subset_inclusion_resp ∘r bool_coefficient_class_resp.

(** The selected identity/collapse representative has its original value. *)

(** 选定恒等或塌缩代表具有原来的值。 *)

Lemma bool_cocycle_all_map_β (b : BoolS)
  : bool_cocycle_all_map_value_resp (bool_cocycle_all_map_repr_resp b) = b.
Proof. destruct b; reflexivity. Qed.

(** Every actual self-map is recovered up to generated homotopy. *)

(** 每个实际自映射均在生成同伦下被恢复。 *)

Lemma bool_cocycle_all_map_η
    (f : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel)
  : bool_cocycle_all_map_repr_resp (bool_cocycle_all_map_value_resp f) ≈S f.
Proof. exact (bool_coefficient_class_η (bool_cocycle_as_coefficient_class_resp f)). Qed.

(** Both transparent directions form an actual setoid isomorphism at
    independent common lift bounds. *)

(** 在独立的共同提升上界中，两个透明方向构成实际广集同构。 *)

Definition bool_cocycle_all_map_iso@{u p +}
  : LiftS@{_ _ u p} (CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel)
      ≅[SetCat@{u p _ _}] LiftS@{_ _ u p} BoolS.
Proof.
  exists (bool_cocycle_all_map_value_resp^↑S), (bool_cocycle_all_map_repr_resp^↑S).
  split.
  - intros [f]. exact {|lower := bool_cocycle_all_map_η f|}.
  - intros [b]. exact {|lower := bool_cocycle_all_map_β b|}.
Defined.

(** ** Composition of Arbitrary Self-Maps

    The general endomorphism monoid and the previous coefficient-image
    monoid use the same raw composition. Their classifiers agree by
    definition, so the conjunction law extends to all actual self-maps. *)

(** ** 任意自映射的复合

    一般自映射幺半群与此前系数像幺半群使用同一原生复合。其分类器按定义
    一致，因此合取律延拓到全部实际自映射。 *)

Section FullComposition.

(** The invariant of an arbitrary composite is the conjunction of its values. *)

(** 任意复合的不变量为两值的合取。 *)

Lemma bool_cocycle_all_map_mul_value (g f : CocycleHomotopyMonoid BoolS_Monoid)
  : bool_cocycle_all_map_value_resp (g ⋅ f) =
      andb (bool_cocycle_all_map_value_resp g) (bool_cocycle_all_map_value_resp f).
Proof.
  exact (bool_coefficient_class_mul_value
    (bool_cocycle_as_coefficient_class_resp g) (bool_cocycle_as_coefficient_class_resp f)).
Qed.

(** The actual identity has value true. *)

(** 实际恒等映射的值为 true。 *)

Lemma bool_cocycle_all_map_unit_value
  : bool_cocycle_all_map_value_resp (1 : CocycleHomotopyMonoid BoolS_Monoid) = true.
Proof. reflexivity. Qed.

(** All Boolean-model self-maps commute under generated homotopy. *)

(** 全部 Boolean 模型自映射在生成同伦下交换。 *)

Lemma bool_cocycle_all_map_mul_comm (f g : CocycleHomotopyMonoid BoolS_Monoid)
  : f ⋅ g ≈S g ⋅ f.
Proof.
  exact (bool_coefficient_class_mul_comm
    (bool_cocycle_as_coefficient_class_resp f) (bool_cocycle_as_coefficient_class_resp g)).
Qed.

(** Every such self-map is idempotent under generated homotopy. *)

(** 每个这样的自映射在生成同伦下幂等。 *)

Lemma bool_cocycle_all_map_mul_idem (f : CocycleHomotopyMonoid BoolS_Monoid)
  : f ⋅ f ≈S f.
Proof. exact (bool_coefficient_class_mul_idem (bool_cocycle_as_coefficient_class_resp f)). Qed.

End FullComposition.
