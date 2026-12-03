From Cats Require Export Instance.Bool.CocyclePairIntertwining.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Stable Dynamics of Commuting Boolean-Pair Maps

    Keep the original fifth and sixth iterates. Composition laws require
    the supplied commutation equation, not invertibility. This finite
    calculation does not extend the shared iteration interface. *)

(** * 交换 Boolean 对映射的稳定动力学

    保留原第五及第六次迭代。复合律要求给定交换方程，而非可逆性。
    此有限计算不扩张共享迭代接口。 *)

(** The two relevant native powers preserve commuting composition. *)

(** 两个相关原生幂保持交换复合。 *)

Lemma bool_pair_end_stable_comp (c d : BoolPairEndCode)
  (H : BoolPairEndComp c d = BoolPairEndComp d c)
  : BoolPairEndPower (BoolPairEndComp c d) 5 =
      BoolPairEndComp (BoolPairEndPower d 5) (BoolPairEndPower c 5) ∧
    BoolPairEndPower (BoolPairEndComp c d) 6 =
      BoolPairEndComp (BoolPairEndPower c 6) (BoolPairEndPower d 6).
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in H; try discriminate H; split; reflexivity.
Qed.

(** ** Given Commuting Actual Maps

    Compare the original actual composite with the original factor paths
    in NatEq; no equality of witness records is imposed. *)

(** ** 给定交换实际映射

    按 NatEq 比较原实际复合与原分解路径，不要求见证记录相等。 *)

Section Commuting.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv b) ≈N (b ∘Nv a)).

(** The stable inverse preserves composition in reverse factor order. *)

(** 稳定逆按相反因子次序保持复合。 *)

Lemma bool_pair_stable_inverse_comp
  : BoolPairStableInverseN (a ∘Nv b) ≈N (BoolPairStableInverseN b ∘Nv BoolPairStableInverseN a).
Proof.
  pose proof (bool_pair_end_encode_proper _ _ H) as E.
  repeat rewrite bool_pair_end_encode_comp in E.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableInverseN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  repeat rewrite bool_pair_end_encode_comp.
  exact (fst (bool_pair_end_stable_comp _ _ E)).
Qed.

(** The selected stable projector preserves the same composition order. *)

(** 所选稳定投影保持同一复合次序。 *)

Lemma bool_pair_stable_projector_comp
  : BoolPairStableProjectorN (a ∘Nv b) ≈N
      (BoolPairStableProjectorN a ∘Nv BoolPairStableProjectorN b).
Proof.
  pose proof (bool_pair_end_encode_proper _ _ H) as E.
  repeat rewrite bool_pair_end_encode_comp in E.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableProjectorN.
  repeat rewrite bool_pair_end_encode_comp.
  repeat rewrite bool_pair_iterate_encode.
  repeat rewrite bool_pair_end_encode_comp.
  exact (snd (bool_pair_end_stable_comp _ _ E)).
Qed.

(** The other original map commutes with the stable inverse by accepted intertwining. *)

(** 由已接收交织律，另一原映射与稳定逆交换。 *)

Lemma bool_pair_stable_inverse_commute
  : (b ∘Nv BoolPairStableInverseN a) ≈N (BoolPairStableInverseN a ∘Nv b).
Proof. apply (bool_pair_stable_inverse_intertwine a a b). symmetry. exact H. Qed.

(** The same supplied intertwiner also commutes with the stable projector. *)

(** 同一给定交织映射也与稳定投影交换。 *)

Lemma bool_pair_stable_projector_map_commute
  : (b ∘Nv BoolPairStableProjectorN a) ≈N (BoolPairStableProjectorN a ∘Nv b).
Proof. apply (bool_pair_stable_projector_intertwine a a b). symmetry. exact H. Qed.

End Commuting.
