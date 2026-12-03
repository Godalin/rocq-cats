From Cats Require Export Instance.Bool.CocyclePairStableInverse.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * A Finite Criterion for the Original Stable-Part Inverse

    Commutation, the inverse sandwich and cancellation after the transient
    part determine the original fifth iterate. This finite-model result
    introduces no generalized-inverse structure or default choice. *)

(** * 原稳定部分逆的有限判据

    交换、逆夹心及暂态部分后的消去确定原第五次迭代。
    此有限模型结果不引入广义逆结构或默认选择。 *)

(** Native uniqueness includes singular maps, where full-inverse uniqueness does not apply. *)

(** 原生唯一性包含奇异映射，此时整个模型上的逆唯一性不适用。 *)

Lemma bool_pair_end_stable_inverse_unique (c d : BoolPairEndCode)
  (C : BoolPairEndComp c d = BoolPairEndComp d c)
  (S : BoolPairEndComp (BoolPairEndComp d c) d = d)
  (T : BoolPairEndComp (BoolPairEndPower c 3) d = BoolPairEndPower c 2)
  : d = BoolPairEndPower c 5.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in C,S,T;
    try discriminate C; try discriminate S; try discriminate T; reflexivity.
Qed.

(** ** Given Actual Candidate Data

    Retain the supplied candidate and all three specified NatEq boundaries;
    compare only arrow actions, never records or evidence. *)

(** ** 给定实际候选数据

    保留给定候选及全部三个指定 NatEq 边界；仅比较箭头作用，
    不比较记录或证据。 *)

Section Actual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).

(** Every candidate satisfying the three equations agrees with the original fifth iterate. *)

(** 满足三条方程的每个候选均与原第五次迭代一致。 *)

Lemma bool_pair_stable_inverse_unique
  (C : (a ∘Nv b) ≈N (b ∘Nv a))
  (S : ((b ∘Nv a) ∘Nv b) ≈N b)
  (T : (BoolPairIterateN a 3 ∘Nv b) ≈N BoolPairIterateN a 2)
  : b ≈N BoolPairStableInverseN a.
Proof.
  apply (fst (bool_pair_end_code_eq_iff _ _)) in C,S,T.
  rewrite !bool_pair_end_encode_comp in C,S,T.
  rewrite (bool_pair_end_encode_comp b a) in C,S.
  rewrite !bool_pair_iterate_encode in T.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableInverseN.
  rewrite bool_pair_iterate_encode. exact (bool_pair_end_stable_inverse_unique _ _ C S T).
Qed.

(** The three equations are exactly the candidate criterion, not merely sufficient. *)

(** 三条方程恰为候选判据，而非仅仅充分条件。 *)

Lemma bool_pair_stable_inverse_iff
  : ((a ∘Nv b) ≈N (b ∘Nv a) ∧
     ((b ∘Nv a) ∘Nv b) ≈N b ∧
     (BoolPairIterateN a 3 ∘Nv b) ≈N BoolPairIterateN a 2) ↔
    b ≈N BoolPairStableInverseN a.
Proof.
  split.
  - intros [C [S T]]. exact (bool_pair_stable_inverse_unique C S T).
  - intro E. split.
    + rewrite E. transitivity (BoolPairStableProjectorN a).
      * apply bool_pair_stable_inverse_r.
      * symmetry. apply bool_pair_stable_inverse_l.
    + split.
      * rewrite E. apply bool_pair_stable_inverse_sandwich.
      * rewrite E. apply bool_pair_stable_inverse_cancel.
Qed.

End Actual.
