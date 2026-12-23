From Cats.Set.Simplicial Require Export Cocycle.Invertibility.
From Cats Require Export Data.Bool.CocycleSwap.
From Cats Require Import Data.Bool.CocycleEquivalences.

(** * Coefficient Invertibility in Actual Boolean Models

    The swap's original inverse supplies fullness, whose same preimages
    reconstruct an actual inverse. Collapse fails both coefficient and
    recovered-coefficient criteria. No inverse choices are installed globally. *)

(** * 实际 Boolean 模型中的系数可逆性

    交换的原逆提供满性，同批原像重构实际逆。塌缩既不满足原系数判据，也不
    满足恢复系数判据。不全局安装任何逆选择。 *)

(** The existing swap gives a selected full-faithfulness witness. *)

(** 已有交换给出选定全忠实见证。 *)

Definition bool_pair_swap_fully_faithful : is_fully_faithful BoolPairSwapF
  := cocycle_coefficient_equiv_fully_faithful BoolPairSwapF bool_pair_swap_equivalence.

(** Reconstruct an actual model inverse using precisely these fullness preimages. *)

(** 恰用这些满性原像重构实际模型逆。 *)

Definition bool_pair_swap_from_fullness : is_cocycle_homotopy_equiv BoolPairSwapN
  := cocycle_fully_faithful_coefficient_equiv BoolPairSwapF bool_pair_swap_fully_faithful.

(** The collapse coefficient functor is not fully faithful. *)

(** 塌缩系数函子并非全忠实。 *)

Lemma bool_collapse_not_fully_faithful : ¬ is_fully_faithful BoolCollapseF.
Proof.
  intro H. apply bool_cocycle_collapse_not_homotopy_equiv.
  exact (cocycle_fully_faithful_coefficient_equiv BoolCollapseF H).
Qed.

(** The criterion for arbitrary maps detects the same failure after recovery. *)

(** 任意映射的判据在恢复后检测到同一失败。 *)

Lemma bool_collapse_recovery_not_fully_faithful
  : ¬ is_fully_faithful (CocycleRecoveredF BoolCocycleCollapseN).
Proof.
  intro H. apply bool_cocycle_collapse_not_homotopy_equiv.
  exact (cocycle_recovered_fully_faithful_equiv BoolCocycleCollapseN H).
Qed.
