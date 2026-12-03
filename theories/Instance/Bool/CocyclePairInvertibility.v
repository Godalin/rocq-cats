From Cats Require Export Instance.Bool.CocyclePairEndomorphisms.
From Cats Require Import Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural.

(** * A Native Invertibility Test for Boolean Pair Maps

    The determinant and adjugate use original Boolean coefficients. The
    inverse construction keeps the supplied actual forward map, and does
    not identify independently chosen inverse witnesses. *)

(** * Boolean 对映射的原生可逆判据

    行列式及伴随使用原 Boolean 系数。逆构造保留给定的实际正向映射，
    不等同独立选择的逆见证。 *)

(** The characteristic-two determinant of the two coefficient columns. *)

(** 两个系数列在特征二中的行列式。 *)

Definition BoolPairEndDet (c : BoolPairEndCode) : bool
  := xorb (andb (fst (fst c)) (snd (snd c)))
      (andb (snd (fst c)) (fst (snd c))).

(** The adjugate is native data even for singular codes. *)

(** 伴随对奇异编码也为原生数据。 *)

Definition BoolPairEndAdj (c : BoolPairEndCode) : BoolPairEndCode
  := ((snd (snd c), snd (fst c)), (fst (snd c), fst (fst c))).

(** A nonzero determinant makes the adjugate cancel on the left. *)

(** 非零行列式使伴随从左消去。 *)

Lemma bool_pair_end_adj_l (c : BoolPairEndCode) (H : BoolPairEndDet c = true)
  : ∀ x : BoolPairMonoid,
      @fmap _ _ (BoolPairEndCoefficientF (BoolPairEndAdj c)) tt tt
        (@fmap _ _ (BoolPairEndCoefficientF c) tt tt x) ≈S x.
Proof.
  destruct c as [[a b] [d e]]. destruct a,b,d,e; cbn in H; try discriminate H;
    intros [r s]; destruct r,s; split; reflexivity.
Qed.

(** The same adjugate cancels on the right. *)

(** 同一伴随从右消去。 *)

Lemma bool_pair_end_adj_r (c : BoolPairEndCode) (H : BoolPairEndDet c = true)
  : ∀ x : BoolPairMonoid,
      @fmap _ _ (BoolPairEndCoefficientF c) tt tt
        (@fmap _ _ (BoolPairEndCoefficientF (BoolPairEndAdj c)) tt tt x) ≈S x.
Proof.
  destruct c as [[a b] [d e]]. destruct a,b,d,e; cbn in H; try discriminate H;
    intros [r s]; destruct r,s; split; reflexivity.
Qed.

(** Reuse the selected coefficient inverse construction for actual cylinders. *)

(** 复用选定系数逆构造得到实际柱。 *)

Definition bool_pair_end_decoded_inverse (c : BoolPairEndCode) (H : BoolPairEndDet c = true)
  : is_cocycle_homotopy_equiv (BoolPairEndDecode c)
  := cocycle_coefficient_inverse_homotopy_equiv (BoolPairEndCoefficientF c)
      (BoolPairEndCoefficientF (BoolPairEndAdj c))
      (bool_pair_end_adj_l c H) (bool_pair_end_adj_r c H).

(** Nonzero distinct basis images force the native determinant to be true. *)

(** 非零互异基像迫使原生行列式为真。 *)

Lemma bool_pair_end_det_valid (c : BoolPairEndCode)
  (H1 : fst c = (false,false) -> False)
  (H2 : snd c = (false,false) -> False)
  (H12 : fst c = snd c -> False) : BoolPairEndDet c = true.
Proof.
  destruct c as [[a b] [d e]]. destruct a,b,d,e; try reflexivity;
    exfalso; cbn in H1,H2,H12; auto.
Qed.

(** A given actual inverse forces the computed determinant to be nonzero. *)

(** 给定实际逆迫使计算出的行列式非零。 *)

Lemma bool_pair_end_inverse_det (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : is_cocycle_homotopy_equiv a) : BoolPairEndDet (BoolPairEndEncode a) = true.
Proof.
  pose proof (bool_pair_aut_basis_valid (CocycleAutOfHomotopy a H)) as [H1 [H2 H12]].
  apply bool_pair_end_det_valid; assumption.
Qed.

(** Transport the selected adjugate inverse to the original forward map. *)

(** 将选定伴随逆运输到原正向映射。 *)

Definition bool_pair_end_inverse (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndDet (BoolPairEndEncode a) = true) : is_cocycle_homotopy_equiv a
  := cocycle_is_iso_homotopy_equiv a
      (@is_iso_equiv (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _
        (BoolPairEndDecode (BoolPairEndEncode a)) a (bool_pair_end_decode_encode a)
        (cocycle_homotopy_equiv_is_iso _
          (bool_pair_end_decoded_inverse (BoolPairEndEncode a) H))).

(** Computed invertibility is equivalent to an actual inverse witness. *)

(** 计算可逆性等价于实际逆见证。 *)

Lemma bool_pair_end_invertible_iff (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : is_cocycle_homotopy_equiv a ↔ BoolPairEndDet (BoolPairEndEncode a) = true.
Proof. split; [apply bool_pair_end_inverse_det | apply bool_pair_end_inverse]. Qed.

(** The inverse data are exactly the decoded adjugate, not a new choice. *)

(** 逆数据恰为解码伴随，并非新选择。 *)

Lemma bool_pair_end_inverse_map (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndDet (BoolPairEndEncode a) = true)
  : (bool_pair_end_inverse a H).1 = BoolPairEndDecode (BoolPairEndAdj (BoolPairEndEncode a)).
Proof. reflexivity. Qed.

(** Compare with an independently supplied reverse only through the specified NatEq. *)

(** 仅通过指定 NatEq 与独立给定反向比较。 *)

Lemma bool_pair_end_inverse_unique (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : is_cocycle_homotopy_equiv a) (K : BoolPairEndDet (BoolPairEndEncode a) = true)
  : (bool_pair_end_inverse a K).1 ≈N H.1.
Proof.
  pose (T := bool_pair_end_inverse a K).
  change (T.1 ≈N H.1).
  destruct T as [b [L R]], H as [c [S U]].
  exact (@inverse_unique (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ a b c
    (fst (cocycle_homotopy_equiv_is_iso a (b; (L,R))).2)
    (snd (cocycle_homotopy_equiv_is_iso a (c; (S,U))).2)).
Qed.
