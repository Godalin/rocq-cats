From Cats.Set.Simplicial Require Export
  Cocycle.AutomorphismTransport.
From Cats Require Export Data.Bool.CocycleAutomorphismAction.
From Cats Require Import Data.Bool.CocycleEquivalences.

Local Open Scope algebra_scope.

(** * Noncommutative Transport of Actual Automorphisms

    Conjugate the existing second adjacent swap by the supplied first swap
    equivalence. This is transport of actual maps, not a quotient operation. *)

(** * 实际自同构的非交换运输

    沿给定的第一相邻交换等价共轭已有第二相邻交换。这是实际映射的运输，
    而非商上的运算。 *)

(** Keep the original swap equivalence and its stored reverse. *)

(** 保留原交换等价及其所存反向映射。 *)

Definition BoolTripleAutSwapTransportF : Fct B(BoolTripleAutGroup) B(BoolTripleAutGroup)
  := CocycleAutTransportF BoolTripleSwap12N bool_triple_swap12_equivalence.

(** Conjugation is the original group multiplication in its specified order. *)

(** 共轭是按指定顺序进行的原群乘法。 *)

Lemma bool_triple_aut_transport_mul (f : BoolTripleAutGroup)
  : @fmap _ _ BoolTripleAutSwapTransportF tt tt f ≈S
      (BoolTripleSwap12Aut ⋅ f) ⋅ BoolTripleSwap12Aut.
Proof. reflexivity.
Qed.

(** The transported second generator exchanges the first and third coordinates. *)

(** 运输后的第二生成元交换第一与第三坐标。 *)

Lemma bool_triple_transport_swap23 (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt
      (@fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut) x ≈S
        ((snd x, snd (fst x)), fst (fst x)).
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.

(** This conjugation is not the identity action on the automorphism group. *)

(** 此共轭不是自同构群上的恒等作用。 *)

Lemma bool_triple_transport_not_identity
  : ¬ (@fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut ≈S
      BoolTripleSwap23Aut).
Proof.
  intro H.
  assert (E : @fmap _ _ BoolTripleAutActionF tt tt
      (@fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut) ≈
      @fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap23Aut).
  { rewrite H. reflexivity. }
  specialize (E ((true, true), false)).
  destruct (Bool.diff_false_true (fst (fst E))).
Qed.
