From Stdlib Require Import Arith.PeanoNat.
From Cats Require Export Instance.Bool.CocyclePairCompleteConjugacy.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Finite Dynamics of the Original Boolean-Pair Maps

    Use Stdlib iteration, not a new monoid bundle on codes. The uniform
    period is six after step two; the sixth iterate projects onto the
    stable part without choosing an image object. *)

(** * 原 Boolean 对映射的有限动力学

    使用 Stdlib 迭代，不在编码上新建幺半群 bundle。
    第二步后具有统一周期六；第六次迭代投影到稳定部分，不选择像对象。 *)

(** Iterate the existing native composition. *)

(** 迭代已有原生复合。 *)

Definition BoolPairEndPower (c : BoolPairEndCode) (n : nat) : BoolPairEndCode
  := Nat.iter n (BoolPairEndComp c) BoolPairEndId.

(** Iterate the original supplied actual map from its identity. *)

(** 从恒等开始迭代给定原实际映射。 *)

Definition BoolPairIterateN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (n : nat)
  : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := Nat.iter n (fun f => a ∘Nv f) IdN.

(** Encoding preserves these original actual iterates. *)

(** 编码保持这些原实际迭代。 *)

Lemma bool_pair_iterate_encode a n
  : BoolPairEndEncode (BoolPairIterateN a n) = BoolPairEndPower (BoolPairEndEncode a) n.
Proof.
  induction n as [|n IH]; [reflexivity |].
  change (BoolPairEndEncode (a ∘Nv BoolPairIterateN a n) =
    BoolPairEndComp (BoolPairEndEncode a) (BoolPairEndPower (BoolPairEndEncode a) n)).
  rewrite bool_pair_end_encode_comp, IH. reflexivity.
Qed.

(** Iteration respects specified equality by the existing encoding law. *)

(** 迭代通过已有编码律保持指定相等。 *)

Global Instance bool_pair_iterate_proper : Proper (NatEq ==> eq ==> NatEq) BoolPairIterateN.
Proof.
  intros a b E n m H. subst m.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_iterate_encode, (bool_pair_end_encode_proper a b E). reflexivity.
Qed.

(** Every native orbit repeats with period six after step two. *)

(** 每个原生轨道在第二步后以周期六重复。 *)

Lemma bool_pair_end_power_period c n : BoolPairEndPower c (n + 8) = BoolPairEndPower c (n + 2).
Proof.
  induction n as [|n IH].
  - destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity.
  - change (BoolPairEndComp c (BoolPairEndPower c (n + 8)) =
      BoolPairEndComp c (BoolPairEndPower c (n + 2))).
    rewrite IH. reflexivity.
Qed.

(** The same uniform period compares original maps only in NatEq. *)

(** 同一统一周期仅按 NatEq 比较原映射。 *)

Lemma bool_pair_iterate_period a n : BoolPairIterateN a (n + 8) ≈N BoolPairIterateN a (n + 2).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_iterate_encode. apply bool_pair_end_power_period.
Qed.

(** Retain the original sixth iterate as an explicit stable-part projector. *)

(** 保留原第六次迭代作为显式稳定部分投影。 *)

Definition BoolPairStableProjectorN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := BoolPairIterateN a 6.

(** The stable-part projector is idempotent without an invertibility premise. *)

(** 稳定部分投影无需可逆前提即幂等。 *)

Lemma bool_pair_stable_projector_idempotent a
  : (BoolPairStableProjectorN a ∘Nv BoolPairStableProjectorN a) ≈N BoolPairStableProjectorN a.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableProjectorN.
  rewrite bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** It commutes with the original map, retaining both original composition paths. *)

(** 它与原映射交换，保留两条原复合路径。 *)

Lemma bool_pair_stable_projector_commute a
  : (BoolPairStableProjectorN a ∘Nv a) ≈N (a ∘Nv BoolPairStableProjectorN a).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableProjectorN.
  rewrite !bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.

(** The second iterate already lands in the stable part. *)

(** 第二次迭代已落入稳定部分。 *)

Lemma bool_pair_stable_projector_absorb a
  : (BoolPairStableProjectorN a ∘Nv BoolPairIterateN a 2) ≈N BoolPairIterateN a 2.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairStableProjectorN.
  rewrite bool_pair_end_encode_comp, !bool_pair_iterate_encode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; reflexivity.
Qed.
