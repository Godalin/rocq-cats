From Cats Require Export Instance.Bool.CocyclePairCentralizerInverse.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocyclePairCanonicalDecomposition Instance.Bool.CocyclePairIntertwining
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Closure of the Explicit Commuting Family

    Compute coordinates in the same selected normal frame. Composition,
    pointwise sum and stable inverse stay in the original family, without
    selecting an algebra structure or requiring invertibility. *)

(** * 显式交换映射族的闭合性

    在同一所选标准坐标中计算参数。复合、点态和及稳定逆仍属于原族，
    不选择代数结构，也不要求可逆性。 *)

(** Read the given map's original coefficient action in the supplied normal frame. *)

(** 在给定标准坐标中读取给定映射的原系数作用。 *)

Definition BoolPairCentralizerCoord (a h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := let q := BoolPairConjugator (BoolPairEndEncode a) in
     BoolPairEndComp (BoolPairEndComp q (BoolPairEndEncode h)) (BoolPairEndAdj q).

(** The computed coordinate respects specified map equality, not record equality. *)

(** 计算坐标保持映射的指定相等，而非记录相等。 *)

Global Instance bool_pair_centralizer_coord_proper
  : Proper (NatEq ==> NatEq ==> eq) BoolPairCentralizerCoord.
Proof.
  intros a b E h k K. unfold BoolPairCentralizerCoord.
  rewrite (bool_pair_end_encode_proper a b E), (bool_pair_end_encode_proper h k K). reflexivity.
Qed.

(** The explicit coordinate recovers any supplied commuting map by the accepted completeness law. *)

(** 由已接收完备律，显式坐标恢复任意给定交换映射。 *)

Lemma bool_pair_centralizer_coord_complete (a h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv h) ≈N (h ∘Nv a))
  : h ≈N BoolPairCentralizerN a (BoolPairCentralizerCoord a h).
Proof. exact (bool_pair_centralizer_complete a h H). Qed.

(** The original zero map has its original zero parameter. *)

(** 原零映射具有原零参数。 *)

Lemma bool_pair_centralizer_zero a
  : BoolPairCentralizerN a BoolPairEndZero ≈N BoolPairEndDecode BoolPairEndZero.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairCentralizerN.
  repeat rewrite bool_pair_end_encode_decode.
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; vm_compute; reflexivity.
Qed.

(** The original identity is retained by the same coordinate frame. *)

(** 同一坐标保留原恒等。 *)

Lemma bool_pair_centralizer_identity a
  : BoolPairCentralizerN a BoolPairEndId ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). unfold BoolPairCentralizerN.
  rewrite bool_pair_end_encode_decode.
  change (BoolPairCentralizerCode (BoolPairEndEncode a) BoolPairEndId = BoolPairEndId).
  destruct (BoolPairEndEncode a) as [[r s][t u]]. destruct r,s,t,u; vm_compute; reflexivity.
Qed.

(** ** Given Commuting Actual Maps

    Reuse category laws, pointwise postcomposition and iteration intertwining;
    do not repeat a finite matrix search for these closure arguments. *)

(** ** 给定交换实际映射

    复用范畴律、点态后复合及迭代交织，不为这些闭合性论证重复有限矩阵搜索。 *)

Section Commuting.
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Context (a h k : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv h) ≈N (h ∘Nv a)) (K : (a ∘Nv k) ≈N (k ∘Nv a)).

(** Composition preserves commutation with the original map. *)

(** 复合保持与原映射的交换性。 *)

Lemma bool_pair_commuting_comp
  : (a ∘Nv (h ∘Nv k)) ≈N ((h ∘Nv k) ∘Nv a).
Proof.
  change (@HomEq C _ _ (@comp C _ _ _ a h) (@comp C _ _ _ h a)) in H.
  change (@HomEq C _ _ (@comp C _ _ _ a k) (@comp C _ _ _ k a)) in K.
  change (@HomEq C _ _ (@comp C _ _ _ a (@comp C _ _ _ h k))
    (@comp C _ _ _ (@comp C _ _ _ h k) a)).
  rewrite <- (@comp_assoc C), H, (@comp_assoc C), K, <- (@comp_assoc C). reflexivity.
Qed.

(** Pointwise sum uses the original multiplication-preservation and source-precomposition laws. *)

(** 点态和使用原乘法保持律及源预复合律。 *)

Lemma bool_pair_commuting_sum
  : (a ∘Nv BoolPairSumN h k) ≈N (BoolPairSumN h k ∘Nv a).
Proof.
  rewrite (bool_pair_sum_postcompose h k a), H, K.
  symmetry. exact (cocycle_pointwise_mul_precompose BoolPairMonoid BoolPairMonoid_IsCommMagma h k a).
Qed.

End Commuting.

(** Stable inverse closure requires no invertibility of the supplied commuting map. *)

(** 稳定逆闭合性不要求给定交换映射可逆。 *)

Lemma bool_pair_commuting_stable_inverse (a h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv h) ≈N (h ∘Nv a))
  : (a ∘Nv BoolPairStableInverseN h) ≈N (BoolPairStableInverseN h ∘Nv a).
Proof. exact (bool_pair_stable_inverse_intertwine h h a H). Qed.

(** ** Explicit Coordinates of the Closed Operations

    The coordinate data are transparent and independent of the closure proofs.
    Compare only the original resulting maps in NatEq. *)

(** ** 闭合运算的显式坐标

    坐标数据透明且独立于闭合性证明；仅按 NatEq 比较原结果映射。 *)

Section Family.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (d e : BoolPairEndCode).
Let h := BoolPairCentralizerN a d.
Let k := BoolPairCentralizerN a e.

(** Recover the original composite with its computed coordinate. *)

(** 由其计算坐标恢复原复合。 *)

Lemma bool_pair_centralizer_comp
  : (h ∘Nv k) ≈N BoolPairCentralizerN a (BoolPairCentralizerCoord a (h ∘Nv k)).
Proof.
  apply bool_pair_centralizer_coord_complete.
  exact (bool_pair_commuting_comp a h k (bool_pair_centralizer_sound a d) (bool_pair_centralizer_sound a e)).
Qed.

(** Recover the original pointwise sum with its computed coordinate. *)

(** 由其计算坐标恢复原点态和。 *)

Lemma bool_pair_centralizer_sum
  : BoolPairSumN h k ≈N BoolPairCentralizerN a (BoolPairCentralizerCoord a (BoolPairSumN h k)).
Proof.
  apply bool_pair_centralizer_coord_complete.
  exact (bool_pair_commuting_sum a h k (bool_pair_centralizer_sound a d) (bool_pair_centralizer_sound a e)).
Qed.

End Family.

(** Recover the original stable inverse using the same coordinate operation. *)

(** 使用同一坐标运算恢复原稳定逆。 *)

Lemma bool_pair_centralizer_stable_inverse
  (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (d : BoolPairEndCode)
  : BoolPairStableInverseN (BoolPairCentralizerN a d) ≈N BoolPairCentralizerN a
      (BoolPairCentralizerCoord a (BoolPairStableInverseN (BoolPairCentralizerN a d))).
Proof.
  apply bool_pair_centralizer_coord_complete.
  exact (bool_pair_commuting_stable_inverse a _ (bool_pair_centralizer_sound a d)).
Qed.
