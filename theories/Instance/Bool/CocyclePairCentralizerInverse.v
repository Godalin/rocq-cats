From Cats Require Export Instance.Bool.CocyclePairCentralizer.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural.

(** * Invertible Members of the Commuting Family

    Inspect the native parameters, retain the same explicit forward map
    and its adjugate, and compare supplied actual inverses only in NatEq.
    No subgroup, default or action structure is selected. *)

(** * 交换映射族的可逆成员

    检查原生参数，保留同一显式正向及其伴随，仅按 NatEq 比较给定实际逆。
    不选择子群、默认或作用结构。 *)

(** The six normal forms give explicit determinant flags on the same parameters. *)

(** 六个标准形在同一参数上给出显式行列式标志。 *)

Definition BoolPairCentralizerDet (c d : BoolPairEndCode) : bool
  := let '((a,b),(e,f)) := d in
     match BoolPairConjugacyNormal c with
     | ((true,false),(false,false)) => andb a f
     | ((false,false),(true,false)) => a
     | ((false,true),(true,false)) => xorb a b
     | ((false,true),(true,true)) => orb a b
     | _ => BoolPairEndDet d
     end.

(** The flag is the determinant of the original parameterized map. *)

(** 此标志是原参数化映射的行列式。 *)

Lemma bool_pair_centralizer_det (c d : BoolPairEndCode)
  : BoolPairEndDet (BoolPairCentralizerCode c d) = BoolPairCentralizerDet c d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; vm_compute; reflexivity.
Qed.

(** The same adjugate inverse commutes with the given finite code. *)

(** 同一伴随逆与给定有限编码交换。 *)

Lemma bool_pair_end_commuting_inverse (c d : BoolPairEndCode)
  (E : BoolPairEndComp c d = BoolPairEndComp d c) (H : BoolPairEndDet d = true)
  : BoolPairEndComp c (BoolPairEndAdj d) = BoolPairEndComp (BoolPairEndAdj d) c.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in E,H; try discriminate E; try discriminate H; vm_compute; reflexivity.
Qed.

(** ** A Supplied Parameter with Positive Flag

    Use the existing actual inverse interface and original coefficient inverse laws. *)

(** ** 标志为真的给定参数

    使用已有实际逆接口及原系数逆规律。 *)

Section GivenCode.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (d : BoolPairEndCode)
  (D : BoolPairCentralizerDet (BoolPairEndEncode a) d = true).
Let r := BoolPairCentralizerCode (BoolPairEndEncode a) d.
Let positive : BoolPairEndDet r = true
  := eq_trans (bool_pair_centralizer_det _ _) D.

(** Keep the original family map as forward and its same decoded adjugate as reverse. *)

(** 保留原族映射作为正向，同一解码伴随作为反向。 *)

Definition bool_pair_centralizer_inverse : @is_iso C _ _ (BoolPairCentralizerN a d)
  := cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF r)
      (BoolPairEndCoefficientF (BoolPairEndAdj r))
      (bool_pair_end_adj_l r positive) (bool_pair_end_adj_r r positive).

(** The stored inverse, not a new parameter choice, also commutes. *)

(** 所存逆也交换，而非另选参数。 *)

Lemma bool_pair_centralizer_reverse_sound
  : (a ∘Nv bool_pair_centralizer_inverse.1) ≈N (bool_pair_centralizer_inverse.1 ∘Nv a).
Proof.
  change ((a ∘Nv BoolPairEndDecode (BoolPairEndAdj r)) ≈N
    (BoolPairEndDecode (BoolPairEndAdj r) ∘Nv a)).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. repeat rewrite bool_pair_end_encode_decode.
  apply bool_pair_end_commuting_inverse; [apply bool_pair_centralizer_code_sound | exact positive].
Qed.

(** An independently supplied reverse agrees by specified equality, not equality of records. *)

(** 独立给定反向按指定相等一致，而非记录相等。 *)

Lemma bool_pair_centralizer_inverse_selected (K : @is_iso C _ _ (BoolPairCentralizerN a d))
  : bool_pair_centralizer_inverse.1 ≈N K.1.
Proof.
  exact (@inverse_unique C _ _ (BoolPairCentralizerN a d) _ _
    (fst bool_pair_centralizer_inverse.2) (snd K.2)).
Qed.

End GivenCode.

(** ** Arbitrary Supplied Actual Maps

    Invertibility data for the original map are retained through the accepted
    determinant criterion, without replacing its forward action. *)

(** ** 任意给定实际映射

    原映射的可逆数据通过已接收行列式判据保留，不替换其正向作用。 *)

Section Actual.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).

(** Invertible commuting maps are exactly the positive-flag members of the same family. *)

(** 可逆交换映射恰为同一族中标志为真的成员。 *)

Lemma bool_pair_centralizer_invertible_iff
  : (((a ∘Nv b) ≈N (b ∘Nv a)) ∧ is_cocycle_homotopy_equiv b) ↔
    (∃ d : BoolPairEndCode, b ≈N BoolPairCentralizerN a d ∧
      BoolPairCentralizerDet (BoolPairEndEncode a) d = true).
Proof.
  split.
  - intros [E H].
    pose proof (bool_pair_centralizer_complete a b E) as K.
    eexists. split; [exact K |].
    pose proof (bool_pair_end_encode_proper _ _ K) as U.
    unfold BoolPairCentralizerN in U. rewrite bool_pair_end_encode_decode in U.
    rewrite <- bool_pair_centralizer_det, <- U. exact (bool_pair_end_inverse_det b H).
  - intros [d [E D]]. split.
    + apply (snd (bool_pair_centralizer_iff a b)). exists d. exact E.
    + apply bool_pair_end_inverse.
      pose proof (bool_pair_end_encode_proper _ _ E) as U.
      unfold BoolPairCentralizerN in U. rewrite bool_pair_end_encode_decode in U.
      rewrite U, bool_pair_centralizer_det. exact D.
Qed.

End Actual.
