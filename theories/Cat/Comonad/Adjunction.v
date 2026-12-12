From Cats Require Export Cat.Comonad.Core.
From Cats Require Import
  Cat.Adjunction
  Cat.Monad.Adjunction.

Local Open Scope comonad_scope.

(** * The Comonad Induced by an Adjunction

    Given [F ⊣ U], use the monad of the opposite adjunction. Its
    endofunctor acts by [F ∘F U] on the target of [F]. *)

(** * 伴随诱导的余 Monad

    给定 [F ⊣ U]，取反伴随的 Monad。其自函子在 [F] 的目标范畴上按
    [F ∘F U] 作用。 *)

Section InducedComonad.
Context {C D : Cat} {F : Fct C D} {U : Fct D C} (A : F ⊣ U).

Definition AdjComonad : Comonad D := AdjMonad (OpAdj A).

(** Extraction is the counit of the given adjunction. *)

(** 提取就是给定伴随的余单位。 *)

Lemma adj_comonad_counit (Y : D)
  : ε[AdjComonad] Y ≈ adj_counit A Y.
Proof. exact (adj_op_unit A Y). Qed.

(** Duplication inserts the unit between the two functors. *)

(** 复制在两个函子之间插入单位。 *)

Lemma adj_comonad_comul (Y : D)
  : δ[AdjComonad] Y ≈ fmap F (adj_unit A (U Y)).
Proof.
  exact (fmap_proper (IsFct := isFct F) _ _ (adj_op_counit A (U Y))).
Qed.

End InducedComonad.
