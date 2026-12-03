From Cats Require Export Instance.Bool.CocyclePairInvertibility.
From Cats Require Import Cat.Core Cat.Functor.Core Cat.Natural.

(** * Three Native Normal Forms for Boolean Pair Maps

    Explicit left and right invertible changes reduce each original map to
    zero, projection or identity by specified NatEq. Only this finite model
    is considered; no code bundle or general field theory is chosen. *)

(** * Boolean 对映射的三个原生标准形

    显式左右可逆变换按指定 NatEq 将每个原映射化为零、投影或恒等。
    仅考虑此有限模型，不选择编码 bundle 或一般域理论。 *)

(** The three native rank tags. *)

(** 三个原生秩标记。 *)

Inductive BoolPairRank : Set := PairRankZero | PairRankOne | PairRankTwo.

(** Nonzero determinant distinguishes rank two; the zero code distinguishes rank zero. *)

(** 非零行列式区分秩二；零编码区分秩零。 *)

Definition BoolPairEndRank (c : BoolPairEndCode) : BoolPairRank
  := if BoolPairEndDet c then PairRankTwo else
      match c with ((false,false),(false,false)) => PairRankZero | _ => PairRankOne end.

(** Projection retains the first original coefficient. *)

(** 投影保留第一个原系数。 *)

Definition BoolPairEndProjection : BoolPairEndCode := ((true,false),(false,false)).

(** The normal form selected by the native rank. *)

(** 由原生秩选定的标准形。 *)

Definition BoolPairEndNormal (c : BoolPairEndCode) : BoolPairEndCode
  := match BoolPairEndRank c with
     | PairRankZero => BoolPairEndZero
     | PairRankOne => BoolPairEndProjection
     | PairRankTwo => BoolPairEndId
     end.

(** The adjugate handles rank two; otherwise move a nonzero column to the first basis vector. *)

(** 伴随处理秩二；其余情况将非零列送到第一个基向量。 *)

Definition BoolPairEndLeft (c : BoolPairEndCode) : BoolPairEndCode
  := if BoolPairEndDet c then BoolPairEndAdj c else
      match (match fst c with (false,false) => snd c | v => v end) with
      | (false,true) => ((false,true),(true,false))
      | (true,true) => ((false,true),(true,true))
      | _ => BoolPairEndId
      end.

(** A column exchange or shear reduces the remaining first row. *)

(** 列交换或剪切化简剩余的第一行。 *)

Definition BoolPairEndRight (c : BoolPairEndCode) : BoolPairEndCode
  := let m := BoolPairEndComp (BoolPairEndLeft c) c in
     match fst (fst m), fst (snd m) with
     | false,true => ((false,true),(true,false))
     | true,true => ((true,false),(true,true))
     | _,_ => BoolPairEndId
     end.

(** Every selected left change has a positive invertibility flag. *)

(** 每个所选左变换都具有正可逆标志。 *)

Lemma bool_pair_end_left_positive (c : BoolPairEndCode) : BoolPairEndDet (BoolPairEndLeft c) = true.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** Every selected right change has a positive invertibility flag. *)

(** 每个所选右变换都具有正可逆标志。 *)

Lemma bool_pair_end_right_positive (c : BoolPairEndCode) : BoolPairEndDet (BoolPairEndRight c) = true.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** The computed changes produce the selected normal code in their original order. *)

(** 计算出的变换按原顺序得到所选标准编码。 *)

Lemma bool_pair_end_normalize (c : BoolPairEndCode)
  : BoolPairEndComp (BoolPairEndLeft c) (BoolPairEndComp c (BoolPairEndRight c)) = BoolPairEndNormal c.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** The left actual equivalence retains its explicit adjugate reverse. *)

(** 左实际等价保留其显式伴随反向。 *)

Definition bool_pair_end_left_equivalence (c : BoolPairEndCode)
  : is_cocycle_homotopy_equiv (BoolPairEndDecode (BoolPairEndLeft c))
  := bool_pair_end_decoded_inverse _ (bool_pair_end_left_positive c).

(** The right actual equivalence retains its explicit adjugate reverse. *)

(** 右实际等价保留其显式伴随反向。 *)

Definition bool_pair_end_right_equivalence (c : BoolPairEndCode)
  : is_cocycle_homotopy_equiv (BoolPairEndDecode (BoolPairEndRight c))
  := bool_pair_end_decoded_inverse _ (bool_pair_end_right_positive c).

(** Compare the original supplied actual map, not an equality of representative records. *)

(** 比较给定的原实际映射，而非代表记录的相等。 *)

Lemma bool_pair_end_actual_normalize (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : (BoolPairEndDecode (BoolPairEndLeft (BoolPairEndEncode a)) ∘Nv
      (a ∘Nv BoolPairEndDecode (BoolPairEndRight (BoolPairEndEncode a)))) ≈N
    BoolPairEndDecode (BoolPairEndNormal (BoolPairEndEncode a)).
Proof.
  pose (c := BoolPairEndEncode a).
  transitivity (BoolPairEndDecode (BoolPairEndLeft c) ∘Nv
    (BoolPairEndDecode c ∘Nv BoolPairEndDecode (BoolPairEndRight c))).
  - unfold c. rewrite bool_pair_end_decode_encode. reflexivity.
  - transitivity (BoolPairEndDecode
      (BoolPairEndComp (BoolPairEndLeft c) (BoolPairEndComp c (BoolPairEndRight c)))).
    + symmetry. rewrite !bool_pair_end_decode_comp. reflexivity.
    + rewrite bool_pair_end_normalize. reflexivity.
Qed.

(** Normalization preserves the native rank tag. *)

(** 标准化保留原生秩标记。 *)

Lemma bool_pair_end_rank_normal (c : BoolPairEndCode)
  : BoolPairEndRank (BoolPairEndNormal c) = BoolPairEndRank c.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** Applying the computed normal selector twice makes no further change. *)

(** 对计算标准形选择器应用两次不再产生变化。 *)

Lemma bool_pair_end_normal_idempotent (c : BoolPairEndCode)
  : BoolPairEndNormal (BoolPairEndNormal c) = BoolPairEndNormal c.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.
