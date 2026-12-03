From Cats Require Export Instance.Bool.CocyclePairInvertibleConjugacy.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.

(** * The Exact Invertible Conjugacy Criterion

    Compare the normal representatives. Keep an explicit coordinate
    change and its adjugate, using specified equality throughout. *)

(** * 精确可逆共轭判据

    比较标准代表。保留显式坐标变换及其伴随，始终使用指定相等。 *)

(** Pass through the accepted common normal form. *)

(** 经由已接收的共同标准形。 *)

Definition BoolPairInvertibleBetween (c d : BoolPairEndCode) : BoolPairEndCode
  := BoolPairEndComp (BoolPairEndAdj (BoolPairInvertibleConjugator d)) (BoolPairInvertibleConjugator c).

(** The between-map coordinate change is invertible. *)

(** 映射间坐标变换可逆。 *)

Lemma bool_pair_invertible_between_positive (c d : BoolPairEndCode)
  : BoolPairEndDet (BoolPairInvertibleBetween c d) = true.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]]. destruct a,b,e,f,g,h,i,j; reflexivity.
Qed.

(** Equal normal representatives give the original target code after conjugation. *)

(** 标准代表相等时，共轭后得到原目标编码。 *)

Lemma bool_pair_invertible_between_normal (c d : BoolPairEndCode)
  (Hc : BoolPairEndDet c = true) (Hd : BoolPairEndDet d = true)
  (E : BoolPairInvertibleNormal c = BoolPairInvertibleNormal d)
  : BoolPairEndComp (BoolPairEndComp (BoolPairInvertibleBetween c d) c)
      (BoolPairEndAdj (BoolPairInvertibleBetween c d)) = d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hd,E; try discriminate Hc;
    try discriminate Hd; try discriminate E; reflexivity.
Qed.

(** Encoding arbitrary actual conjugation compares the supplied reverse with
    the adjugate only by NatEq. No invertibility assumption on the map is needed. *)

(** 编码任意实际共轭，仅按 NatEq 比较给定逆与伴随；无需映射自身可逆。 *)

Lemma bool_pair_actual_conjugation_code
  (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (i : @iso (FctCat (Δ^op) SetCat@{Set Set _ _}) BoolPairCocycleModel BoolPairCocycleModel)
  : BoolPairEndEncode (@fmap _ _ (EndMonoidConjugationF i) tt tt a) =
    BoolPairEndComp (BoolPairEndComp (BoolPairEndEncode i.1) (BoolPairEndEncode a))
      (BoolPairEndAdj (BoolPairEndEncode i.1)).
Proof.
  pose (Hi := cocycle_is_iso_homotopy_equiv i.1 i.2).
  pose proof (bool_pair_end_inverse_det i.1 Hi) as D.
  pose proof (bool_pair_end_inverse_unique i.1 Hi D) as U.
  change (BoolPairEndDecode (BoolPairEndAdj (BoolPairEndEncode i.1)) ≈N i.2.1) in U.
  pose proof (bool_pair_end_encode_proper _ _ U) as V.
  rewrite bool_pair_end_encode_decode in V.
  rewrite (@end_monoid_conjugation_map (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ i a).
  change (BoolPairEndEncode ((i.1 ∘Nv a) ∘Nv i.2.1) =
    BoolPairEndComp (BoolPairEndComp (BoolPairEndEncode i.1) (BoolPairEndEncode a))
      (BoolPairEndAdj (BoolPairEndEncode i.1))).
  rewrite !bool_pair_end_encode_comp, <- V. reflexivity.
Qed.

(** ** Original Actual Maps and Given Inverses

    Inverse uniqueness compares a supplied reverse with the adjugate only
    by NatEq; it does not replace the supplied isomorphism. *)

(** ** 原实际映射及给定逆

    逆唯一性仅按 NatEq 比较给定反向与伴随，并不替换给定同构。 *)

Section Actual.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let q := BoolPairInvertibleBetween (BoolPairEndEncode a) (BoolPairEndEncode b).

(** Store the explicit between-map coordinate change and its same adjugate. *)

(** 存储显式映射间坐标变换及其同一伴随。 *)

Definition BoolPairInvertibleBetweenIso : @iso C BoolPairCocycleModel BoolPairCocycleModel.
Proof.
  exists (BoolPairEndDecode q).
  exact (cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF q)
    (BoolPairEndCoefficientF (BoolPairEndAdj q))
    (bool_pair_end_adj_l q (bool_pair_invertible_between_positive _ _))
    (bool_pair_end_adj_r q (bool_pair_invertible_between_positive _ _))).
Defined.

(** Equal normal representatives conjugate the original actual map to the original target. *)

(** 标准代表相等时，原实际映射共轭到原目标。 *)

Lemma bool_pair_invertible_between_actual
  (Ha : BoolPairEndDet (BoolPairEndEncode a) = true)
  (Hb : BoolPairEndDet (BoolPairEndEncode b) = true)
  (E : BoolPairInvertibleNormal (BoolPairEndEncode a) =
       BoolPairInvertibleNormal (BoolPairEndEncode b))
  : @fmap _ _ (EndMonoidConjugationF BoolPairInvertibleBetweenIso) tt tt a ≈N b.
Proof.
  rewrite (@end_monoid_conjugation_map C _ _ BoolPairInvertibleBetweenIso a).
  change (((BoolPairEndDecode q ∘Nv a) ∘Nv BoolPairEndDecode (BoolPairEndAdj q)) ≈N b).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_end_encode_comp, !bool_pair_end_encode_decode.
  exact (bool_pair_invertible_between_normal _ _ Ha Hb E).
Qed.

(** Any given actual coordinate isomorphism preserves the native representative. *)

(** 任意给定实际坐标同构均保持原生代表。 *)

Lemma bool_pair_invertible_actual_normal
  (Ha : BoolPairEndDet (BoolPairEndEncode a) = true)
  (i : @iso C BoolPairCocycleModel BoolPairCocycleModel)
  : BoolPairInvertibleNormal (BoolPairEndEncode
      (@fmap _ _ (EndMonoidConjugationF i) tt tt a)) =
    BoolPairInvertibleNormal (BoolPairEndEncode a).
Proof.
  rewrite bool_pair_actual_conjugation_code.
  apply bool_pair_invertible_normal_invariant; [exact Ha |].
  exact (bool_pair_end_inverse_det i.1 (cocycle_is_iso_homotopy_equiv i.1 i.2)).
Qed.

(** Conjugacy of invertible actual maps is exactly equality of their normal representatives. *)

(** 可逆实际映射共轭恰为标准代表相等。 *)

Lemma bool_pair_invertible_actual_conjugacy_iff
  (Ha : BoolPairEndDet (BoolPairEndEncode a) = true)
  (Hb : BoolPairEndDet (BoolPairEndEncode b) = true)
  : (∃ i : @iso C BoolPairCocycleModel BoolPairCocycleModel,
      @fmap _ _ (EndMonoidConjugationF i) tt tt a ≈N b) ↔
    BoolPairInvertibleNormal (BoolPairEndEncode a) =
    BoolPairInvertibleNormal (BoolPairEndEncode b).
Proof.
  split.
  - intros [i E]. pose proof (bool_pair_invertible_actual_normal Ha i) as F.
    pose proof (bool_pair_end_encode_proper _ _ E) as G.
    cbn zeta in F. rewrite G in F. symmetry. exact F.
  - intro E. exists BoolPairInvertibleBetweenIso. exact (bool_pair_invertible_between_actual Ha Hb E).
Qed.

End Actual.
