From Cats Require Export
  Cat.Profunctor.Promonad.Strength
  Cat.Computational.Arrow.Core.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope computation_scope.
Local Open Scope ob_scope.

(** * Reconstructing a Computational Arrow

    Strong promonad operations give a computation category with the
    original value objects. Its pure functor and supplied strength form
    a computational Arrow. This direction is coend-free and does not
    assert a monoid-object or roundtrip equivalence. *)

(** * 重建计算 Arrow

    强 promonad 运算给出一个以原值为对象的计算范畴。其纯函子与给定强度组成
    计算 Arrow。此方向不依赖 coend，也不声称幺半群对象或往返等价。 *)

(** ** The Same Computations and Context Action

    Fix the selected operations, strength and their compatibility witness.
    The derived category retains the given hom-setoids. Unit equations
    convert the strength's endpoint laws into pure-computation composition
    laws, so no additional naturality or respectfulness field is needed. *)

(** ** 相同计算与上下文作用

    固定选定运算、强度及其相容性见证。导出范畴保留给定 Hom 广集，单位方程
    将强度端点律转为纯计算复合律，故无需另外的自然性或保相等字段。 *)

Section Reconstruction.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) (SP : HasProfStrength (MC := MC) P).
Context (HS : IsPromonadStrength MC H SP).

(** Every data projection is the original pure lift or context action.
    The remaining fields are derived laws in the specified equality. *)

(** 每个数据投影都是原纯提升或上下文作用，其余字段为指定相等中的导出定律。 *)

Program Definition ArrowOfPromonadOps
  : @Arrow C (PromonadCompCat P H) MC
  := MakeArrow (PromonadPureF P H)
      {|arrow_context X Y Z f := (prof_strength (S := SP) Z) f
      |}.
Next Obligation.
  intros f g E. exact (func_proper ((prof_strength (S := SP) Z)) f g E).
Qed.
Next Obligation.
  transitivity pureᵖ[H; Z ⊲ f].
  - exact (promonad_strength_pure HS Z f).
  - unfold tensor_map. rewrite tensor_sequence_left. reflexivity.
Qed.
Next Obligation. exact (promonad_strength_seq HS Z f g). Qed.
Next Obligation.
  change ((prof_strength (S := SP) Z) f ⋙ᵖ[H] pureᵖ[H; h ⊗ id[Y]] ≈S
    pureᵖ[H; h ⊗ id[X]] ⋙ᵖ[H] (prof_strength (S := SP) W) f).
  transitivity (rmap[P; h ⊗ id[Y]] ((prof_strength (S := SP) Z) f)).
  - apply (promonad_unit_r (isPromonadOps H)).
  - transitivity (lmap[P; h ⊗ id[X]] ((prof_strength (S := SP) W) f)).
    + symmetry. exact (prof_strength_context (HasProfStrength := SP) h X Y f).
    + symmetry. apply (promonad_unit_l (isPromonadOps H)).
Qed.
Next Obligation.
  change ((prof_strength (S := SP) 𝐈) f ⋙ᵖ[H] pureᵖ[H; λ[Y]] ≈S
    pureᵖ[H; λ[X]] ⋙ᵖ[H] f).
  transitivity (rmap[P; λ[Y]] ((prof_strength (S := SP) 𝐈) f)).
  - apply (promonad_unit_r (isPromonadOps H)).
  - transitivity (lmap[P; λ[X]] f).
    + exact (prof_strength_unit (HasProfStrength := SP) X Y f).
    + symmetry.
      exact (@promonad_unit_l C P _ _ (isPromonadOps H)
        (𝐈 ⊗ X) X Y (λ[X]) f).
Qed.
Next Obligation.
  change ((prof_strength (S := SP) (Z ⊗ W)) f ⋙ᵖ[H] pureᵖ[H; α[Z; W; Y]] ≈S
    pureᵖ[H; α[Z; W; X]] ⋙ᵖ[H] (prof_strength (S := SP) Z) ((prof_strength (S := SP) W) f)).
  transitivity (rmap[P; α[Z; W; Y]] ((prof_strength (S := SP) (Z ⊗ W)) f)).
  - apply (promonad_unit_r (isPromonadOps H)).
  - transitivity (lmap[P; α[Z; W; X]]
      ((prof_strength (S := SP) Z) ((prof_strength (S := SP) W) f))).
    + symmetry. exact (prof_strength_assoc (HasProfStrength := SP) Z W X Y f).
    + symmetry.
      exact (@promonad_unit_l C P _ _ (isPromonadOps H)
        ((Z ⊗ W) ⊗ X) (Z ⊗ (W ⊗ X)) (Z ⊗ (W ⊗ Y))
        (α[Z; W; X]) ((prof_strength (S := SP) Z) ((prof_strength (S := SP) W) f))).
Qed.

End Reconstruction.
