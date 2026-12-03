From Cats Require Export Instance.Bool.CocyclePairRankOneConjugacyCriterion.
From Cats Require Import Instance.Bool.CocycleModel Instance.Bool.CocyclePairOrbits
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.

(** * Explicit Invertible Conjugacy Normal Forms

    The six invertible Boolean matrices reduce to identity, swap or a
    three-cycle. Native tables preserve an explicit change and its adjugate;
    actual conjugation reuses the general endomorphism interface. *)

(** * 显式可逆共轭标准形

    六个可逆 Boolean 矩阵化为恒等、交换或三循环。
    原生表保留显式变换及其伴随；实际共轭复用一般自态射接口。 *)

(** Separate identity, nonidentity trace-zero and trace-one representatives.
    The invertibility premise below excludes all invalid default cases. *)

(** 区分恒等、非恒等迹零及迹一代表；后续可逆前提排除所有无效默认情形。 *)

Definition BoolPairInvertibleNormal (c : BoolPairEndCode) : BoolPairEndCode
  := match c with
     | ((true,false),(false,true)) => BoolPairEndId
     | _ => if xorb (fst (fst c)) (snd (snd c))
            then ((false,true),(true,true)) else ((false,true),(true,false))
     end.

(** Explicit changes for the three representatives not already in normal form. *)

(** 对三个尚非标准形的代表给出显式变换。 *)

Definition BoolPairInvertibleConjugator (c : BoolPairEndCode) : BoolPairEndCode
  := match c with
     | ((true,false),(true,true)) => ((true,true),(false,true))
     | ((true,true),(false,true)) => ((false,true),(true,true))
     | ((true,true),(true,false)) => ((false,true),(true,false))
     | _ => BoolPairEndId
     end.

(** Every selected change has the same adjugate inverse. *)

(** 每个所选变换均具有同一伴随逆。 *)

Lemma bool_pair_invertible_conjugator_positive (c : BoolPairEndCode)
  : BoolPairEndDet (BoolPairInvertibleConjugator c) = true.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; reflexivity. Qed.

(** Conjugation yields the indicated original finite representative. *)

(** 共轭得到所示原有限代表。 *)

Lemma bool_pair_invertible_conjugacy_normal (c : BoolPairEndCode)
  (H : BoolPairEndDet c = true)
  : BoolPairEndComp (BoolPairEndComp (BoolPairInvertibleConjugator c) c)
      (BoolPairEndAdj (BoolPairInvertibleConjugator c)) = BoolPairInvertibleNormal c.
Proof. destruct c as [[a b][d e]]. destruct a,b,d,e; cbn in H; try discriminate H; reflexivity. Qed.

(** The native representative is invariant under any invertible coordinate change. *)

(** 原生代表在任意可逆坐标变换下不变。 *)

Lemma bool_pair_invertible_normal_invariant (c q : BoolPairEndCode)
  (Hc : BoolPairEndDet c = true) (Hq : BoolPairEndDet q = true)
  : BoolPairInvertibleNormal (BoolPairEndComp (BoolPairEndComp q c) (BoolPairEndAdj q)) =
    BoolPairInvertibleNormal c.
Proof.
  destruct c as [[a b][e f]], q as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in Hc,Hq; try discriminate Hc; try discriminate Hq; reflexivity.
Qed.

(** ** The Original Actual Self-Map

    Retain the computed coordinate map and its specified inverse without
    registering any model structure or global action. *)

(** ** 原实际自映射

    保留计算出的坐标映射及指定逆，不注册模型结构或全局作用。 *)

Section Actual.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Let C := FctCat (Δ^op) SetCat@{Set Set _ _}.
Let q := BoolPairInvertibleConjugator (BoolPairEndEncode a).

(** Package the explicit forward and its original decoded adjugate. *)

(** 打包显式正向及其原解码伴随。 *)

Definition BoolPairInvertibleConjugatingIso : @iso C BoolPairCocycleModel BoolPairCocycleModel.
Proof.
  exists (BoolPairEndDecode q).
  exact (cocycle_coefficient_inverse_is_iso (BoolPairEndCoefficientF q)
    (BoolPairEndCoefficientF (BoolPairEndAdj q))
    (bool_pair_end_adj_l q (bool_pair_invertible_conjugator_positive _))
    (bool_pair_end_adj_r q (bool_pair_invertible_conjugator_positive _))).
Defined.

(** General conjugation sends the original actual map to its decoded normal form. *)

(** 一般共轭将原实际映射送到其解码标准形。 *)

Lemma bool_pair_invertible_actual_conjugacy (H : BoolPairEndDet (BoolPairEndEncode a) = true)
  : @fmap _ _ (EndMonoidConjugationF BoolPairInvertibleConjugatingIso) tt tt a ≈N
    BoolPairEndDecode (BoolPairInvertibleNormal (BoolPairEndEncode a)).
Proof.
  rewrite (@end_monoid_conjugation_map C _ _ BoolPairInvertibleConjugatingIso a).
  change (((BoolPairEndDecode q ∘Nv a) ∘Nv BoolPairEndDecode (BoolPairEndAdj q)) ≈N
    BoolPairEndDecode (BoolPairInvertibleNormal (BoolPairEndEncode a))).
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  rewrite !bool_pair_end_encode_comp, !bool_pair_end_encode_decode.
  exact (bool_pair_invertible_conjugacy_normal _ H).
Qed.

End Actual.
