From Cats Require Export Instance.Set.Simplicial.Cocycle.InverseCriterion.
From Cats Require Import Cat.Functor.FullyFaithful.

(** * Full Faithfulness and Actual Model Invertibility

    The general inverse on indexed image objects already preserves units
    and composition. For one-object coefficient categories, its source has
    the same native arrows as the target coefficient category. No common
    Hom bound, choice axiom or independent inverse-law proof is needed. *)

(** * 全忠实性与实际模型可逆性

    索引像对象上的一般逆已保持单位与复合。对单对象系数范畴，其源具有与目标
    系数范畴相同的原生箭头。不需要共同 Hom 上界、选择公理或独立的逆律证明。 *)

(** ** The Same Chosen Fullness Preimages

    Fix two coefficient monoids and a fully faithful coefficient functor.
    Reuse its existing indexed-image inverse without changing its preimages. *)

(** ** 同一选定满性原像

    固定两个系数幺半群及一个全忠实系数函子，复用已有索引像逆而不改变其原像。 *)

Section FullInverse.
Context {M N : Monoid} (F : Fct B(M) B(N)) (H : is_fully_faithful F).
Let I := FullyFaithfulInverseF F H.

(** The one-object source view retains the general inverse's native action. *)

(** 单对象源视图保留一般逆的原生作用。 *)

Program Definition CocycleFullInverseF : Fct B(N) B(M)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := @fmap _ _ I tt tt f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g E. exact (@fmap_proper _ _ _ _ (isFct I) tt tt f g E). Qed.
Next Obligation. exact (@fmap_id _ _ _ _ (isFct I) tt). Qed.
Next Obligation. exact (@fmap_comp _ _ _ _ (isFct I) tt tt tt f g). Qed.

(** Lifting an image is the general inverse's left action equation. *)

(** 提升像给出一般逆的左作用方程。 *)

Lemma cocycle_full_inverse_l (x : M)
  : @fmap _ _ CocycleFullInverseF tt tt (@fmap _ _ F tt tt x) ≈S x.
Proof. exact (fully_faithful_preimage_image F H x). Qed.

(** Mapping the chosen preimage is its right action equation. *)

(** 映射选定原像给出其右作用方程。 *)

Lemma cocycle_full_inverse_r (x : N)
  : @fmap _ _ F tt tt (@fmap _ _ CocycleFullInverseF tt tt x) ≈S x.
Proof. exact (fully_faithful_image_preimage F H x). Qed.

End FullInverse.

(** ** Inverse Actions Supply Full Faithfulness

    Given inverse coefficient functors, fullness retains the supplied
    reverse action as each preimage. Faithfulness uses its left inverse law. *)

(** ** 逆作用提供全忠实性

    给定互逆系数函子，满性保留给定反向作用作为每个原像；忠实性使用其左逆律。 *)

Section InverseActions.
Context {M N : Monoid} (F : Fct B(M) B(N)) (G : Fct B(N) B(M))
    (L : ∀ x : M, @fmap _ _ G tt tt (@fmap _ _ F tt tt x) ≈S x)
    (R : ∀ x : N, @fmap _ _ F tt tt (@fmap _ _ G tt tt x) ≈S x).

(** The full witness preserves the actual reverse coefficient map. *)

(** 满性见证保留实际反向系数映射。 *)

Definition cocycle_inverse_fully_faithful : is_fully_faithful F.
Proof.
  split.
  - intros [] [] y. exists (@fmap _ _ G tt tt y). exact (R y).
  - intros [] [] x y E. transitivity (@fmap _ _ G tt tt (@fmap _ _ F tt tt x)).
    + symmetry. apply L.
    + transitivity (@fmap _ _ G tt tt (@fmap _ _ F tt tt y)).
      * exact (@fmap_proper _ _ _ _ (isFct G) tt tt _ _ E).
      * apply L.
Defined.

End InverseActions.

(** ** All Actual Model Maps

    Fix independent coefficient monoids and model bounds. Recovery detects
    invertibility without replacing the supplied forward map by its image. *)

(** ** 所有实际模型映射

    固定独立系数幺半群及模型上界。恢复检测可逆性，不将给定正向映射替换为其像。 *)

Section ModelCriterion.
Universes u p.
Context {M N : Monoid}
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)).

(** The given homotopy inverse supplies computational coefficient preimages. *)

(** 给定同伦逆提供可计算系数原像。 *)

Definition cocycle_equiv_recovered_fully_faithful (H : is_cocycle_homotopy_equiv a)
  : is_fully_faithful (CocycleRecoveredF a)
  := cocycle_inverse_fully_faithful (CocycleRecoveredF a) (CocycleInverseCoefficientF a H)
      (cocycle_inverse_coefficient_l a H) (cocycle_inverse_coefficient_r a H).

(** Retain the original forward map and the coefficient-induced selected inverse. *)

(** 保留原正向映射及系数诱导的选定逆。 *)

Definition cocycle_recovered_fully_faithful_equiv
    (H : is_fully_faithful (CocycleRecoveredF a)) : is_cocycle_homotopy_equiv a.
Proof.
  pose (G := CocycleFullInverseF (CocycleRecoveredF a) H).
  apply (cocycle_inverse_of_actions a (CocycleCoefficientN G)).
  - intro x. transitivity (@fmap _ _ G tt tt (@fmap _ _ (CocycleRecoveredF a) tt tt x)).
    + apply cocycle_map_recovery_β.
    + apply cocycle_full_inverse_l.
  - intro x. transitivity (@fmap _ _ (CocycleRecoveredF a) tt tt (@fmap _ _ G tt tt x)).
    + apply (@fmap_proper _ _ _ _ (isFct (CocycleRecoveredF a)) tt tt).
      apply cocycle_map_recovery_β.
    + apply cocycle_full_inverse_r.
Defined.

(** Complete criterion for arbitrary actual cocycle maps. *)

(** 任意实际 cocycle 映射的完整判据。 *)

Lemma cocycle_equiv_iff_recovered_fully_faithful
  : is_cocycle_homotopy_equiv a ↔ is_fully_faithful (CocycleRecoveredF a).
Proof. split; [apply cocycle_equiv_recovered_fully_faithful | apply cocycle_recovered_fully_faithful_equiv]. Qed.

End ModelCriterion.

(** ** Originally Supplied Coefficient Functors

    The coefficient round trip identifies the same criterion directly on
    the given functor's action, not on its natural-isomorphism class. *)

(** ** 原给定系数函子

    系数往返将同一判据直接识别在给定函子的作用上，而非其自然同构类上。 *)

Section CoefficientCriterion.
Universes u p.
Context {M N : Monoid} (F : Fct B(M) B(N)).
Let a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N) := CocycleCoefficientN F.

(** Use the original fullness witness to choose an actual model inverse. *)

(** 使用原满性见证选择实际模型逆。 *)

Definition cocycle_fully_faithful_coefficient_equiv (H : is_fully_faithful F)
  : is_cocycle_homotopy_equiv a
  := cocycle_coefficient_inverse_homotopy_equiv F (CocycleFullInverseF F H)
      (cocycle_full_inverse_l F H) (cocycle_full_inverse_r F H).

(** The original functor is full and faithful when its actual model map is invertible. *)

(** 原函子在其实际模型映射可逆时全忠实。 *)

Definition cocycle_coefficient_equiv_fully_faithful (H : is_cocycle_homotopy_equiv a)
  : is_fully_faithful F.
Proof.
  pose (G := CocycleInverseCoefficientF a H).
  apply (cocycle_inverse_fully_faithful F G).
  - intro x. transitivity (@fmap _ _ G tt tt (@fmap _ _ (CocycleRecoveredF a) tt tt x)).
    + apply (@fmap_proper _ _ _ _ (isFct G) tt tt). symmetry. apply cocycle_map_recovery_β.
    + exact (cocycle_inverse_coefficient_l a H x).
  - intro x. transitivity (@fmap _ _ (CocycleRecoveredF a) tt tt (@fmap _ _ G tt tt x)).
    + symmetry. exact (cocycle_map_recovery_β F (@fmap _ _ G tt tt x)).
    + exact (cocycle_inverse_coefficient_r a H x).
Defined.

(** Complete criterion without a common bound on the two native Hom sizes. *)

(** 不要求两侧原生 Hom 大小具有共同上界的完整判据。 *)

Lemma cocycle_coefficient_equiv_iff_fully_faithful
  : is_cocycle_homotopy_equiv a ↔ is_fully_faithful F.
Proof. split; [apply cocycle_coefficient_equiv_fully_faithful | apply cocycle_fully_faithful_coefficient_equiv]. Qed.

End CoefficientCriterion.
