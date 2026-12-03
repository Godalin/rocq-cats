From Cats Require Export Instance.Bool.CocyclePairCentralizerPolynomial.
From Cats Require Import Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

(** * Unique Boolean Polynomial Coordinates

    For a non-scalar map, the four commuting maps have unique coefficients
    of identity and the original map. Keep both coefficients computational. *)

(** * 唯一 Boolean 多项式坐标

    对非标量映射，四个交换映射具有唯一的恒等及原映射系数；保留两个系数的计算。 *)

(** Evaluate the two supplied coefficients using only original codes. *)

(** 仅用原编码求值给定的两个系数。 *)

Definition BoolPairPolynomialCode (c : BoolPairEndCode) (p : bool * bool) : BoolPairEndCode
  := match p with
     | (false,false) => BoolPairEndZero
     | (true,false) => BoolPairEndId
     | (false,true) => c
     | (true,true) => BoolPairEndXor c BoolPairEndId
     end.

(** Read a nonzero off-diagonal entry first; otherwise use the diagonal
    difference. The scalar case is deliberately not an inverse claim. *)

(** 优先读取非零非对角元，否则使用对角差；不对标量情形声称逆性质。 *)

Definition BoolPairPolynomialCoordCode (c d : BoolPairEndCode) : bool * bool
  := let '((a,b),(e,f)) := c in
     let '((g,h),(i,j)) := d in
     let v := if b then h else if e then i else xorb g j in
     (xorb g (andb v a), v).

(** The computed coefficients recover the supplied coefficients without searching. *)

(** 计算系数无需搜索即可恢复给定系数。 *)

Lemma bool_pair_polynomial_coord_code (c : BoolPairEndCode) (p : bool * bool)
  (Z : c <> BoolPairEndZero) (I : c <> BoolPairEndId)
  : BoolPairPolynomialCoordCode c (BoolPairPolynomialCode c p) = p.
Proof.
  destruct c as [[a b][e f]], p as [u v].
  destruct a,b,e,f,u,v; vm_compute in *; intuition congruence.
Qed.

(** Reuse the accepted classification to reconstruct any commuting code. *)

(** 复用已接收分类，重构任意交换编码。 *)

Lemma bool_pair_polynomial_code_reconstruct (c d : BoolPairEndCode)
  (Z : c <> BoolPairEndZero) (I : c <> BoolPairEndId)
  (H : BoolPairEndComp c d = BoolPairEndComp d c)
  : BoolPairPolynomialCode c (BoolPairPolynomialCoordCode c d) = d.
Proof.
  destruct (fst (bool_pair_end_commuting_polynomial c d Z I) H) as [E|[E|[E|E]]];
    subst d; destruct c as [[a b][e f]]; destruct a,b,e,f;
    vm_compute in *; intuition congruence.
Qed.

(** Evaluate on the actual model, retaining the supplied map itself in its branch. *)

(** 在实际模型上求值，并在对应分支保留给定映射自身。 *)

Definition BoolPairPolynomialN (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (p : bool * bool)
  := match p with
     | (false,false) => BoolPairEndDecode BoolPairEndZero
     | (true,false) => IdN
     | (false,true) => a
     | (true,true) => BoolPairSumN a IdN
     end.

(** The selected coordinate is independent of law records and computes from original coefficients. *)

(** 所选坐标独立于定律记录，并由原系数计算。 *)

Definition BoolPairPolynomialCoord (a h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  := BoolPairPolynomialCoordCode (BoolPairEndEncode a) (BoolPairEndEncode h).

(** Actual evaluation retains the native polynomial coefficients. *)

(** 实际求值保留原生多项式系数。 *)

Lemma bool_pair_polynomial_encode a p
  : BoolPairEndEncode (BoolPairPolynomialN a p) = BoolPairPolynomialCode (BoolPairEndEncode a) p.
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.

(** Actual evaluation respects specified equality, not law-record equality. *)

(** 实际求值保持指定相等，而非定律记录相等。 *)

Global Instance bool_pair_polynomial_proper : Proper (NatEq ==> eq ==> NatEq) BoolPairPolynomialN.
Proof.
  intros a b E p q K. subst q. destruct p as [u v]. destruct u,v; cbn; try reflexivity.
  - rewrite E. reflexivity.
  - exact E.
Qed.

(** The transparent coordinate is respectful as a native Boolean pair. *)

(** 透明坐标作为原生 Boolean 对保持相等。 *)

Global Instance bool_pair_polynomial_coord_proper : Proper (NatEq ==> NatEq ==> eq) BoolPairPolynomialCoord.
Proof.
  intros a b E h k K. unfold BoolPairPolynomialCoord.
  rewrite (bool_pair_end_encode_proper _ _ E), (bool_pair_end_encode_proper _ _ K). reflexivity.
Qed.

(** ** Recovery and Uniqueness on the Original Model

    Only the original map must be non-scalar. Do not impose invertibility. *)

(** ** 原模型上的恢复及唯一性

    仅要求原映射非标量，不施加可逆性。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (Z : BoolPairEndEncode a <> BoolPairEndZero) (I : BoolPairEndEncode a <> BoolPairEndId).

(** The given two coefficients are recovered by native coordinate computation. *)

(** 给定的两个系数由原生坐标计算恢复。 *)

Lemma bool_pair_polynomial_coord p
  : BoolPairPolynomialCoord a (BoolPairPolynomialN a p) = p.
Proof.
  unfold BoolPairPolynomialCoord. rewrite bool_pair_polynomial_encode.
  exact (bool_pair_polynomial_coord_code _ p Z I).
Qed.

(** A given commuting actual map is recovered up to its specified equality. *)

(** 给定交换实际映射按其指定相等恢复。 *)

Lemma bool_pair_polynomial_reconstruct h (H : (a ∘Nv h) ≈N (h ∘Nv a))
  : BoolPairPolynomialN a (BoolPairPolynomialCoord a h) ≈N h.
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). rewrite bool_pair_polynomial_encode.
  apply (fst (bool_pair_end_code_eq_iff _ _)) in H.
  repeat rewrite bool_pair_end_encode_comp in H.
  exact (bool_pair_polynomial_code_reconstruct _ _ Z I H).
Qed.

(** Coefficient equality is exactly equality of the evaluated actual maps. *)

(** 系数相等恰好是求值后实际映射的指定相等。 *)

Lemma bool_pair_polynomial_unique p q
  : BoolPairPolynomialN a p ≈N BoolPairPolynomialN a q ↔ p = q.
Proof.
  split.
  - intro E. pose proof (bool_pair_polynomial_coord_proper a a (reflexivity a) _ _ E) as K.
    rewrite !bool_pair_polynomial_coord in K. exact K.
  - intro E. subst q. reflexivity.
Qed.

End Actual.
