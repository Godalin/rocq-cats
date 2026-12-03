From Cats Require Export Instance.Bool.CocyclePairNormalForm.
From Cats Require Import Cat.Core Cat.Functor.Core Cat.Natural.

(** * Two-Sided Equivalence of Actual Boolean Pair Maps

    Rank tags detect precisely the two-sided orbits in this finite model.
    Computed witnesses preserve their selected actual inverses; no code
    bundle, general field theory or global coefficient action is chosen. *)

(** * 实际 Boolean 对映射的双边等价

    秩标记恰检测此有限模型中的双边轨道。计算见证保留所选实际逆；
    不选择编码 bundle、一般域理论或全局系数作用。 *)

(** Native coefficient matrices for the accepted six actual automorphisms. *)

(** 已接收的六个实际自同构的原生系数矩阵。 *)

Definition BoolPairAutMatrix (c : BoolPairAutCode) : BoolPairEndCode
  := match c with
     | PairId => ((true,false),(false,true))
     | PairSwap => ((false,true),(true,false))
     | PairShear => ((true,false),(true,true))
     | PairSwapShear => ((false,true),(true,true))
     | PairShearSwap => ((true,true),(true,false))
     | PairSwapShearSwap => ((true,true),(false,true))
     end.

(** These matrices retain the original representatives' basis images. *)

(** 这些矩阵保留原代表的基像。 *)

Lemma bool_pair_aut_matrix_encode (c : BoolPairAutCode)
  : BoolPairAutMatrix c = BoolPairEndEncode (BoolPairAutDecode c).1.
Proof. destruct c; reflexivity. Qed.

(** Invertible left and right representatives preserve the computed rank. *)

(** 可逆左右代表保留计算秩。 *)

Lemma bool_pair_end_rank_changes (l r : BoolPairAutCode) (c : BoolPairEndCode)
  : BoolPairEndRank (BoolPairEndComp (BoolPairAutMatrix l)
      (BoolPairEndComp c (BoolPairAutMatrix r))) = BoolPairEndRank c.
Proof.
  destruct l,r,c as [[a b][d e]]; destruct a,b,d,e; reflexivity.
Qed.

(** Actual composition recovers the same native code composition. *)

(** 实际复合恢复同一原生编码复合。 *)

Lemma bool_pair_end_encode_comp (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : BoolPairEndEncode (a ∘Nv b) = BoolPairEndComp (BoolPairEndEncode a) (BoolPairEndEncode b).
Proof.
  apply bool_pair_end_decode_injective.
  rewrite bool_pair_end_decode_comp, !bool_pair_end_decode_encode. reflexivity.
Qed.

(** A supplied actual equivalence has the matrix of its unique accepted automorphism code. *)

(** 给定实际等价具有其唯一已接收自同构编码的矩阵。 *)

Lemma bool_pair_end_equivalence_matrix (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : is_cocycle_homotopy_equiv a)
  : BoolPairEndEncode a = BoolPairAutMatrix
      (BoolPairAutEncode (CocycleAutOfHomotopy a H : BoolPairAutGroup)).
Proof.
  rewrite bool_pair_aut_matrix_encode. symmetry.
  apply bool_pair_end_encode_proper.
  exact (bool_pair_aut_decode_encode (CocycleAutOfHomotopy a H)).
Qed.

(** Rank is invariant under arbitrary given actual equivalences, not only representatives. *)

(** 秩在任意给定实际等价下不变，而不只在代表下不变。 *)

Lemma bool_pair_end_actual_rank_changes
  (a l r : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (HL : is_cocycle_homotopy_equiv l) (HR : is_cocycle_homotopy_equiv r)
  : BoolPairEndRank (BoolPairEndEncode (l ∘Nv (a ∘Nv r))) = BoolPairEndRank (BoolPairEndEncode a).
Proof.
  rewrite !bool_pair_end_encode_comp,
    (bool_pair_end_equivalence_matrix l HL), (bool_pair_end_equivalence_matrix r HR).
  apply bool_pair_end_rank_changes.
Qed.

(** Recover a direct left change from the two chosen normalizations. *)

(** 从两个所选标准化恢复直接左变换。 *)

Definition BoolPairOrbitLeft (c d : BoolPairEndCode) : BoolPairEndCode
  := BoolPairEndComp (BoolPairEndAdj (BoolPairEndLeft d)) (BoolPairEndLeft c).

(** The direct right change uses the opposite order of the selected reverses. *)

(** 直接右变换使用所选反向的相反顺序。 *)

Definition BoolPairOrbitRight (c d : BoolPairEndCode) : BoolPairEndCode
  := BoolPairEndComp (BoolPairEndRight c) (BoolPairEndAdj (BoolPairEndRight d)).

(** The computed left change is always invertible. *)

(** 计算左变换总是可逆。 *)

Lemma bool_pair_orbit_left_positive (c d : BoolPairEndCode)
  : BoolPairEndDet (BoolPairOrbitLeft c d) = true.
Proof. destruct c as [[a b][e f]], d as [[g h][i j]]. destruct a,b,e,f,g,h,i,j; reflexivity. Qed.

(** The computed right change is always invertible. *)

(** 计算右变换总是可逆。 *)

Lemma bool_pair_orbit_right_positive (c d : BoolPairEndCode)
  : BoolPairEndDet (BoolPairOrbitRight c d) = true.
Proof. destruct c as [[a b][e f]], d as [[g h][i j]]. destruct a,b,e,f,g,h,i,j; reflexivity. Qed.

(** Equal rank gives the selected native two-sided comparison. *)

(** 相同秩给出所选原生双边比较。 *)

Lemma bool_pair_orbit_codes (c d : BoolPairEndCode)
  (H : BoolPairEndRank c = BoolPairEndRank d)
  : BoolPairEndComp (BoolPairOrbitLeft c d) (BoolPairEndComp c (BoolPairOrbitRight c d)) = d.
Proof.
  destruct c as [[a b][e f]], d as [[g h][i j]].
  destruct a,b,e,f,g,h,i,j; cbn in H; try discriminate H; reflexivity.
Qed.

(** Two-sided equivalence retains both actual maps, their given inverse
    witnesses and the specified comparison, all in Type. *)

(** 双边等价在 Type 中保留两个实际映射、给定逆见证及指定比较。 *)

Definition is_bool_pair_two_sided (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel) : Type
  := ∃ l : BoolPairCocycleModel ⇒ BoolPairCocycleModel,
     ∃ r : BoolPairCocycleModel ⇒ BoolPairCocycleModel,
       (is_cocycle_homotopy_equiv l *
         (is_cocycle_homotopy_equiv r * ((l ∘Nv (a ∘Nv r)) ≈N b)))%type.

(** The native comparison applies to the original supplied actual maps. *)

(** 原生比较适用于给定的原实际映射。 *)

Lemma bool_pair_orbit_actual_compare (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndRank (BoolPairEndEncode a) = BoolPairEndRank (BoolPairEndEncode b))
  : (BoolPairEndDecode (BoolPairOrbitLeft (BoolPairEndEncode a) (BoolPairEndEncode b)) ∘Nv
      (a ∘Nv BoolPairEndDecode (BoolPairOrbitRight (BoolPairEndEncode a) (BoolPairEndEncode b)))) ≈N b.
Proof.
  pose (c := BoolPairEndEncode a). pose (d := BoolPairEndEncode b).
  transitivity (BoolPairEndDecode (BoolPairOrbitLeft c d) ∘Nv
    (BoolPairEndDecode c ∘Nv BoolPairEndDecode (BoolPairOrbitRight c d))).
  - unfold c. rewrite (bool_pair_end_decode_encode a). reflexivity.
  - transitivity (BoolPairEndDecode
      (BoolPairEndComp (BoolPairOrbitLeft c d) (BoolPairEndComp c (BoolPairOrbitRight c d)))).
    + symmetry. rewrite !bool_pair_end_decode_comp. reflexivity.
    + rewrite (bool_pair_orbit_codes c d H). apply bool_pair_end_decode_encode.
Qed.

(** Equal rank constructs the two actual changes with their explicit selected adjugate inverses. *)

(** 相同秩构造两个实际变换及其显式选定伴随逆。 *)

Definition bool_pair_orbit_of_rank (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : BoolPairEndRank (BoolPairEndEncode a) = BoolPairEndRank (BoolPairEndEncode b))
  : is_bool_pair_two_sided a b.
Proof.
  exists (BoolPairEndDecode (BoolPairOrbitLeft (BoolPairEndEncode a) (BoolPairEndEncode b))),
    (BoolPairEndDecode (BoolPairOrbitRight (BoolPairEndEncode a) (BoolPairEndEncode b))).
  split.
  - exact (bool_pair_end_decoded_inverse _ (bool_pair_orbit_left_positive _ _)).
  - split.
    + exact (bool_pair_end_decoded_inverse _ (bool_pair_orbit_right_positive _ _)).
    + exact (bool_pair_orbit_actual_compare a b H).
Defined.

(** Arbitrarily given two-sided witnesses force equal native rank. *)

(** 任意给定双边见证迫使原生秩相等。 *)

Lemma bool_pair_rank_of_orbit (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : is_bool_pair_two_sided a b)
  : BoolPairEndRank (BoolPairEndEncode a) = BoolPairEndRank (BoolPairEndEncode b).
Proof.
  destruct H as [l [r [HL [HR E]]]].
  pose proof (bool_pair_end_encode_proper _ _ E) as K.
  rewrite <- K. symmetry. exact (bool_pair_end_actual_rank_changes a l r HL HR).
Qed.

(** Native rank exactly classifies these finite-model two-sided orbits. *)

(** 原生秩恰分类此有限模型的双边轨道。 *)

Lemma bool_pair_two_sided_iff (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : is_bool_pair_two_sided a b ↔
    BoolPairEndRank (BoolPairEndEncode a) = BoolPairEndRank (BoolPairEndEncode b).
Proof. split; [apply bool_pair_rank_of_orbit | apply bool_pair_orbit_of_rank]. Qed.

(** Transport by specified map equalities keeps both given changes and their
    same inverse witnesses, modifying only the comparison equation. *)

(** 沿指定映射相等运输时，保留两个给定变换及其同一逆见证，仅运输比较方程。 *)

Definition bool_pair_two_sided_equiv
  {a a' b b' : BoolPairCocycleModel ⇒ BoolPairCocycleModel}
  (Ea : a ≈N a') (Eb : b ≈N b') (H : is_bool_pair_two_sided a b)
  : is_bool_pair_two_sided a' b'.
Proof.
  destruct H as [l [r [HL [HR E]]]]. exists l,r. split; [exact HL |].
  split; [exact HR |]. rewrite <- Ea. transitivity b; assumption.
Defined.
