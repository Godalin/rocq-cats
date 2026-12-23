From Cats.Set.Simplicial Require Export Cocycle.AutomorphismImage.
From Cats Require Export
  Data.Bool.CocycleAutomorphismAction
  Data.Bool.CocycleInvertibility.
From Cats Require Import Data.Bool.CocycleEquivalences.

(** * Actual Representatives of Coefficient Automorphisms

    The existing three-Boolean swap is recovered from its coefficient
    functor with chosen fullness data. Every actual automorphism has the
    same round trip, whereas Boolean collapse has no action representative. *)

(** * 系数自同构的实际代表

    从带选定满性数据的系数函子恢复已有三 Boolean 交换。每个实际自同构均
    满足同一往返，而 Boolean 塌缩没有作用代表。 *)

(** Keep the original swap's selected coefficient fullness witness. *)

(** 保留原交换的选定系数满性见证。 *)

Definition bool_triple_swap12_coefficients_fully_faithful : is_fully_faithful BoolTripleSwap12F
  := cocycle_coefficient_equiv_fully_faithful BoolTripleSwap12F bool_triple_swap12_equivalence.

(** Construct an actual group element from those coefficient data. *)

(** 从这些系数数据构造实际群元素。 *)

Definition BoolTripleSwap12CoefficientAut : BoolTripleAutGroup
  := CocycleAutOfCoefficients BoolTripleMonoid BoolTripleSwap12F
      bool_triple_swap12_coefficients_fully_faithful.

(** The original actual map, rather than the fullness records, determines equality. *)

(** 原实际映射而非满性记录决定相等。 *)

Lemma bool_triple_coefficient_swap_is_original
  : BoolTripleSwap12CoefficientAut ≈S BoolTripleSwap12Aut.
Proof. intros n c. refine {|lower := _|}. intros x y z f g. repeat split; reflexivity. Qed.

(** The general eta comparison applies to every actual group element. *)

(** 一般 eta 比较适用于每个实际群元素。 *)

Lemma bool_triple_aut_coefficient_roundtrip (f : BoolTripleAutGroup)
  : CocycleAutOfCoefficients BoolTripleMonoid (CocycleRecoveredF f.1)
      (cocycle_aut_recovered_fully_faithful BoolTripleMonoid f) ≈S f.
Proof. apply cocycle_aut_coefficients_η. Qed.

(** Collapse cannot be represented by any actual Boolean automorphism. *)

(** 塌缩不可能由任何实际 Boolean 自同构表示。 *)

Lemma bool_collapse_no_aut_action
  : ¬ (∃ f : CocycleAutGroup@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _ _ _} BoolS_Monoid,
      ∀ x : BoolS_Monoid,
        @fmap _ _ (CocycleAutActionF BoolS_Monoid) tt tt f x ≈S
          @fmap _ _ BoolCollapseF tt tt x).
Proof.
  intro H. apply bool_collapse_not_fully_faithful.
  exact (cocycle_action_image_fully_faithful BoolS_Monoid BoolCollapseF H).
Qed.
