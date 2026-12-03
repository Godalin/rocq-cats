From Cats Require Export Instance.Bool.CocyclePairPolynomialCoordinates.
From Cats Require Import Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * One Cyclic Triangle Sample

    For a non-scalar Boolean-pair map, choose an explicit vector whose
    original image completes a basis. Recover the existing polynomial
    coordinates from one actual triangle sample, without selecting a structure. *)

(** * 一个循环三角形样本

    对非标量 Boolean 对映射，显式选择一个向量，使其原映射像补成基。
    由一个实际三角形样本恢复已有多项式坐标，不选择结构。 *)

(** Use a coordinate vector when an off-diagonal entry is nonzero;
    otherwise use their sum. No search or scalar cyclicity is asserted. *)

(** 非对角元非零时使用坐标向量，否则使用两者之和；不搜索或声称标量具有循环性。 *)

Definition BoolPairCyclicVector (c : BoolPairEndCode) : BoolPairMonoid
  := if snd (fst c) then (true,false)
     else if fst (snd c) then (false,true) else (true,true).

(** The columns are the same selected vector and its original coefficient image. *)

(** 两列为同一所选向量及其原系数像。 *)

Definition BoolPairCyclicBasis (c : BoolPairEndCode) : BoolPairEndCode
  := (BoolPairCyclicVector c, BoolPairEndApply c (BoolPairCyclicVector c)).

(** Non-scalar matrices give a basis with the original adjugate as inverse. *)

(** 非标量矩阵给出一个以原伴随为逆的基。 *)

Lemma bool_pair_cyclic_basis_positive c (Z : c <> BoolPairEndZero) (I : c <> BoolPairEndId)
  : BoolPairEndDet (BoolPairCyclicBasis c) = true.
Proof. destruct c as [[a b][e f]]. destruct a,b,e,f; vm_compute in *; intuition congruence. Qed.

(** Sampling a polynomial and applying that same adjugate recovers its coefficients. *)

(** 对多项式取样并作用同一伴随，恢复其系数。 *)

Lemma bool_pair_cyclic_polynomial c p (Z : c <> BoolPairEndZero) (I : c <> BoolPairEndId)
  : BoolPairEndApply (BoolPairEndAdj (BoolPairCyclicBasis c))
      (BoolPairEndApply (BoolPairPolynomialCode c p) (BoolPairCyclicVector c)) = p.
Proof.
  destruct c as [[a b][e f]], p as [u v]. destruct a,b,e,f,u,v;
    vm_compute in *; intuition congruence.
Qed.

(** The sample uses the supplied actual map on the original triangle, not its decoded replacement. *)

(** 样本使用给定实际映射作用于原三角形，而非其解码替代。 *)

Definition BoolPairCyclicSample (a h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := two_cocycle_triangle_value_resp (M := BoolPairMonoid)
       (h 2 (two_cocycle_triangle_resp (M := BoolPairMonoid) (BoolPairCyclicVector (BoolPairEndEncode a)))).

(** Actual recovery compares the native sample with original coefficient evaluation. *)

(** 实际恢复比较原生样本及原系数求值。 *)

Lemma bool_pair_cyclic_sample_code a h
  : BoolPairCyclicSample a h =
    BoolPairEndApply (BoolPairEndEncode h) (BoolPairCyclicVector (BoolPairEndEncode a)).
Proof.
  pose proof (bool_pair_end_decode_encode h 2
    (two_cocycle_triangle_resp (M := BoolPairMonoid) (BoolPairCyclicVector (BoolPairEndEncode a)))) as E.
  pose proof (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolPairMonoid)) _ _ E) as K.
  change (BoolPairEndApply (BoolPairEndEncode h) (BoolPairCyclicVector (BoolPairEndEncode a)) ≈S
    BoolPairCyclicSample a h) in K.
  destruct (BoolPairCyclicSample a h) as [u v],
    (BoolPairEndApply (BoolPairEndEncode h) (BoolPairCyclicVector (BoolPairEndEncode a))) as [r s].
  destruct K as [K L]. cbn in K,L. subst. reflexivity.
Qed.

(** Sampling respects the original maps' specified equality. *)

(** 取样保持原映射的指定相等。 *)

Global Instance bool_pair_cyclic_sample_proper : Proper (NatEq ==> NatEq ==> eq) BoolPairCyclicSample.
Proof.
  intros a b E h k K. rewrite !bool_pair_cyclic_sample_code.
  rewrite (bool_pair_end_encode_proper _ _ E), (bool_pair_end_encode_proper _ _ K). reflexivity.
Qed.

(** ** Recovery of Commuting Actual Maps

    Only the original map is non-scalar. Other maps need not be invertible. *)

(** ** 交换实际映射的恢复

    仅原映射非标量，其余映射不必可逆。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Z : BoolPairEndEncode a <> BoolPairEndZero) (I : BoolPairEndEncode a <> BoolPairEndId).

(** The original two coordinates are read from one actual triangle observation. *)

(** 原有两个坐标由一个实际三角形观测读取。 *)

Lemma bool_pair_cyclic_coordinates h (H : (a ∘Nv h) ≈N (h ∘Nv a))
  : BoolPairPolynomialCoord a h =
    BoolPairEndApply (BoolPairEndAdj (BoolPairCyclicBasis (BoolPairEndEncode a))) (BoolPairCyclicSample a h).
Proof.
  rewrite bool_pair_cyclic_sample_code.
  pose proof (bool_pair_polynomial_reconstruct a Z I h H) as E.
  apply (fst (bool_pair_end_code_eq_iff _ _)) in E. rewrite bool_pair_polynomial_encode in E.
  rewrite <- E. symmetry. apply bool_pair_cyclic_polynomial; assumption.
Qed.

(** Two given commuting actual maps agree exactly when their single samples agree. *)

(** 两个给定交换实际映射相等恰好等价于它们的单一样本相等。 *)

Lemma bool_pair_cyclic_sample_eq_iff h k
  (H : (a ∘Nv h) ≈N (h ∘Nv a)) (K : (a ∘Nv k) ≈N (k ∘Nv a))
  : h ≈N k ↔ BoolPairCyclicSample a h = BoolPairCyclicSample a k.
Proof.
  split.
  - intro E. exact (bool_pair_cyclic_sample_proper a a (reflexivity a) h k E).
  - intro E.
    rewrite <- (bool_pair_polynomial_reconstruct a Z I h H),
      <- (bool_pair_polynomial_reconstruct a Z I k K).
    rewrite (bool_pair_cyclic_coordinates h H), (bool_pair_cyclic_coordinates k K), E. reflexivity.
Qed.

End Actual.
