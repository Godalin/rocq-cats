From Cats Require Export Data.Bool.CocyclePairClassification.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Simplicial Require Import Cocycle.AutomorphismAction.
Local Open Scope algebra_scope.

(** * All Boolean-Pair Cocycle Self-Maps

    Two arbitrary coefficient images give sixteen codes. The accepted basis
    theorem and actual-map recovery prove completeness without comparing
    functions or proof records. No group structure on codes is chosen. *)

(** * 全部 Boolean 对 Cocycle 自映射

    两个任意系数像给出十六码。已接收的基定理及实际映射恢复证明完整性，
    无需比较函数或证明记录。不选择编码上的群结构。 *)

(** A code is native data: the two images of the original coefficient basis. *)

(** 编码是原生数据，即原系数基的两个像。 *)

Definition BoolPairEndCode : Set := (BoolPairMonoid * BoolPairMonoid)%type.

(** Evaluate the two Boolean linear coefficients in their original monoid. *)

(** 在原幺半群中求值两个 Boolean 线性系数。 *)

Definition BoolPairEndApply (c : BoolPairEndCode) (x : BoolPairMonoid) : BoolPairMonoid
  := @bop _ (Monoid_hasMagma BoolPairMonoid)
      (if fst x then fst c else (false, false))
      (if snd x then snd c else (false, false)).

(** Native linear evaluation preserves the selected xor monoid. *)

(** 原生线性求值保持所选异或幺半群。 *)

Program Definition BoolPairEndCoefficientF (c : BoolPairEndCode)
  : Fct B(BoolPairMonoid) B(BoolPairMonoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := BoolPairEndApply c f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros [a b] [d e] [H K]. cbn in H, K. subst. split; reflexivity.
Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation.
  destruct c as [[a b] [d e]], f as [r s], g as [t v].
  destruct a, b, d, e, r, s, t, v; split; reflexivity.
Qed.

(** Decode to an actual map of the original simplicial model. *)

(** 解码为原单纯模型上的实际映射。 *)

Definition BoolPairEndDecode (c : BoolPairEndCode)
  : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN (BoolPairEndCoefficientF c).

(** Encoding reads the recovered original coefficient action at its two generators. *)

(** 编码在两个生成元处读取恢复出的原系数作用。 *)

Definition BoolPairEndEncode (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : BoolPairEndCode
  := (@fmap _ _ (CocycleRecoveredF a) tt tt (true, false),
      @fmap _ _ (CocycleRecoveredF a) tt tt (false, true)).

(** Each native code is recovered exactly. *)

(** 每个原生编码均被精确恢复。 *)

Lemma bool_pair_end_encode_decode (c : BoolPairEndCode)
  : BoolPairEndEncode (BoolPairEndDecode c) = c.
Proof. destruct c as [[a b] [d e]]. destruct a, b, d, e; reflexivity. Qed.

(** Every actual self-map has its code's specified action, with no invertibility premise. *)

(** 每个实际自映射具有其编码的指定作用，无需可逆前提。 *)

Lemma bool_pair_end_decode_encode (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : BoolPairEndDecode (BoolPairEndEncode a) ≈N a.
Proof.
  apply (snd (cocycle_recovered_action_eq_iff _ _)).
  apply bool_pair_coefficient_basis.
  - unfold BoolPairEndEncode.
    destruct (@fmap _ _ (CocycleRecoveredF a) tt tt (true, false)) as [b c].
    destruct (@fmap _ _ (CocycleRecoveredF a) tt tt (false, true)) as [d e].
    destruct b, c, d, e; split; reflexivity.
  - unfold BoolPairEndEncode.
    destruct (@fmap _ _ (CocycleRecoveredF a) tt tt (true, false)) as [b c].
    destruct (@fmap _ _ (CocycleRecoveredF a) tt tt (false, true)) as [d e].
    destruct b, c, d, e; split; reflexivity.
Qed.

(** Encoding respects specified equality of actual maps. *)

(** 编码保持实际映射的指定相等。 *)

Global Instance bool_pair_end_encode_proper : Proper (NatEq ==> eq) BoolPairEndEncode.
Proof.
  intros a b E.
  assert (P : ∀ x y : BoolPairMonoid, x ≈S y -> x = y).
  { intros [r s] [t v] [H K]. cbn in H, K. subst. reflexivity. }
  pose proof (fst (cocycle_recovered_action_eq_iff a b) E) as H.
  unfold BoolPairEndEncode. f_equal; apply P; apply H.
Qed.

(** Code equality exactly detects specified equality of actual maps. *)

(** 编码相等恰检测实际映射的指定相等。 *)

Lemma bool_pair_end_code_eq_iff (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : (a ≈N b) ↔ BoolPairEndEncode a = BoolPairEndEncode b.
Proof.
  split; [apply bool_pair_end_encode_proper | intro E].
  transitivity (BoolPairEndDecode (BoolPairEndEncode a)).
  - symmetry. apply bool_pair_end_decode_encode.
  - rewrite E. apply bool_pair_end_decode_encode.
Qed.

(** Composition sends the first code's basis images through the second action. *)

(** 复合将第一个编码的基像送入第二个作用。 *)

Definition BoolPairEndComp (d c : BoolPairEndCode) : BoolPairEndCode
  := (BoolPairEndApply d (fst c), BoolPairEndApply d (snd c)).

(** Native composition decodes to actual vertical composition. *)

(** 原生复合解码为实际纵向复合。 *)

Lemma bool_pair_end_decode_comp (d c : BoolPairEndCode)
  : BoolPairEndDecode (BoolPairEndComp d c) ≈N
      (BoolPairEndDecode d ∘Nv BoolPairEndDecode c).
Proof.
  apply (snd (cocycle_recovered_action_eq_iff _ _)).
  apply bool_pair_coefficient_basis;
    destruct d as [[a b] [e f]], c as [[g h] [i j]];
    destruct a, b, e, f, g, h, i, j; split; reflexivity.
Qed.

(** The code of the original identity map. *)

(** 原恒等映射的编码。 *)

Definition BoolPairEndId : BoolPairEndCode := ((true, false), (false, true)).

(** Both native unit laws retain the original basis images. *)

(** 两个原生单位律保留原基像。 *)

Lemma bool_pair_end_comp_id_l (c : BoolPairEndCode) : BoolPairEndComp BoolPairEndId c = c.
Proof. destruct c as [[a b] [d e]]. destruct a, b, d, e; reflexivity. Qed.

(** The other unit law is native as well. *)

(** 另一单位律也原生成立。 *)

Lemma bool_pair_end_comp_id_r (c : BoolPairEndCode) : BoolPairEndComp c BoolPairEndId = c.
Proof. destruct c as [[a b] [d e]]. destruct a, b, d, e; reflexivity. Qed.

(** Different native codes represent different specified actual maps. *)

(** 不同原生编码代表不同的指定实际映射。 *)

Lemma bool_pair_end_decode_injective (c d : BoolPairEndCode)
  (H : BoolPairEndDecode c ≈N BoolPairEndDecode d) : c = d.
Proof.
  pose proof (bool_pair_end_encode_proper _ _ H) as E.
  rewrite !bool_pair_end_encode_decode in E. exact E.
Qed.

(** Associativity follows from actual vertical composition, not a new case-table proof. *)

(** 结合律由实际纵向复合导出，而非另作分类表证明。 *)

Lemma bool_pair_end_comp_assoc (a b c : BoolPairEndCode)
  : BoolPairEndComp (BoolPairEndComp a b) c = BoolPairEndComp a (BoolPairEndComp b c).
Proof.
  apply bool_pair_end_decode_injective.
  rewrite !bool_pair_end_decode_comp.
  intros n. exact (@comp_assoc SetCat _ _ _ _
    (BoolPairEndDecode a n) (BoolPairEndDecode b n) (BoolPairEndDecode c n)).
Qed.

(** The zero coefficient map is one of the noninvertible actual self-maps. *)

(** 零系数映射是不可逆实际自映射之一。 *)

Definition BoolPairEndZero : BoolPairEndCode := ((false, false), (false, false)).

(** The accepted automorphism basis criterion rules out a given actual inverse. *)

(** 已接收的自同构基判据排除给定的实际逆。 *)

Lemma bool_pair_end_zero_not_invertible
  : ¬ is_cocycle_homotopy_equiv (BoolPairEndDecode BoolPairEndZero).
Proof.
  intro H.
  pose proof (bool_pair_aut_basis_valid
    (CocycleAutOfHomotopy (BoolPairEndDecode BoolPairEndZero) H)) as [K _].
  destruct (K eq_refl).
Qed.

(** The native unit code decodes to the original actual identity. *)

(** 原生单位编码解码为原实际恒等。 *)

Lemma bool_pair_end_decode_id : BoolPairEndDecode BoolPairEndId ≈N IdN.
Proof.
  apply (snd (cocycle_recovered_action_eq_iff _ _)).
  apply bool_pair_coefficient_basis; split; reflexivity.
Qed.
