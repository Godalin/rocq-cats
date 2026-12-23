From Cats Require Export Data.Bool.CocycleShear.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Simplicial Require Import Cocycle.AutomorphismAction.
Local Open Scope algebra_scope.

(** * Basis Detection for Boolean Pair Coefficients

    Fix an arbitrary target monoid and two functors out of the pair coefficients. *)

(** * Boolean 对系数的基检测

    固定任意目标幺半群及两条从对系数出发的函子。 *)

Section Basis.
Context {N : Monoid} (F G : Fct B(BoolPairMonoid) B(N)).

(** The two coordinate generators determine every coefficient action,
    with no inverse or equality of functor records required. *)

(** 两个坐标生成元决定整个系数作用；无需逆或函子记录相等。 *)

Lemma bool_pair_coefficient_basis
  (H1 : @fmap _ _ F tt tt (true, false) ≈ @fmap _ _ G tt tt (true, false))
  (H2 : @fmap _ _ F tt tt (false, true) ≈ @fmap _ _ G tt tt (false, true))
  : ∀ x : BoolPairMonoid, @fmap _ _ F tt tt x ≈ @fmap _ _ G tt tt x.
Proof.
  intros [a b]. destruct a, b.
  - change (@fmap _ _ F tt tt (@comp B(BoolPairMonoid) tt tt tt (true, false) (false, true)) ≈
      @fmap _ _ G tt tt (@comp B(BoolPairMonoid) tt tt tt (true, false) (false, true))).
    rewrite (@fmap_comp _ _ _ _ (isFct F) tt tt tt),
      (@fmap_comp _ _ _ _ (isFct G) tt tt tt), H1, H2. reflexivity.
  - exact H1.
  - exact H2.
  - change (@fmap _ _ F tt tt (@Cat.Core.id B(BoolPairMonoid) tt) ≈ @fmap _ _ G tt tt (@Cat.Core.id B(BoolPairMonoid) tt)).
    rewrite (@fmap_id _ _ _ _ (isFct F) tt), (@fmap_id _ _ _ _ (isFct G) tt). reflexivity.
Qed.

End Basis.

(** * Six Actual Automorphism Representatives

    These are codes for maps up to specified equality, not for inverse records. *)

(** * 六个实际自同构代表

    编码按指定相等分类映射，而非分类逆记录。 *)

Inductive BoolPairAutCode : Set :=
  | PairId | PairSwap | PairShear | PairSwapShear | PairShearSwap | PairSwapShearSwap.

(** Interpret codes using the accepted actual automorphisms and their stored inverses. *)

(** 用已接收的实际自同构及其所存逆解释编码。 *)

Definition BoolPairAutDecode (c : BoolPairAutCode) : BoolPairAutGroup
  := match c with
     | PairId => 1
     | PairSwap => BoolPairSwapAut
     | PairShear => BoolPairShearAut
     | PairSwapShear => BoolPairSwapAut ⋅ BoolPairShearAut
     | PairShearSwap => BoolPairShearAut ⋅ BoolPairSwapAut
     | PairSwapShearSwap => BoolPairSwapAut ⋅ (BoolPairShearAut ⋅ BoolPairSwapAut)
     end.

(** Inspect only the two original coefficient images; invalid pairs default
    to identity, and completeness below excludes that default for invalid data. *)

(** 仅检查两个原系数像；无效对默认给出恒等，后续完整性在自同构上排除无效数据。 *)

Definition BoolPairAutEncode (f : BoolPairAutGroup) : BoolPairAutCode
  := match @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (true, false),
           @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, true) with
     | (true, false), (false, true) => PairId
     | (false, true), (true, false) => PairSwap
     | (true, false), (true, true) => PairShear
     | (false, true), (true, true) => PairSwapShear
     | (true, true), (true, false) => PairShearSwap
     | (true, true), (false, true) => PairSwapShearSwap
     | _, _ => PairId
     end.

(** Every displayed representative is recovered by its native basis images. *)

(** 每个给定代表都由其原生基像恢复。 *)

Lemma bool_pair_aut_encode_decode (c : BoolPairAutCode)
  : BoolPairAutEncode (BoolPairAutDecode c) = c.
Proof. destruct c; reflexivity. Qed.

(** The coefficient basis detects specified equality of actual automorphisms. *)

(** 系数基检测实际自同构的指定相等。 *)

Lemma bool_pair_aut_basis (f g : BoolPairAutGroup)
  (H1 : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (true, false) ≈S
    @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt g (true, false))
  (H2 : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, true) ≈S
    @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt g (false, true)) : f ≈S g.
Proof.
  apply (snd (cocycle_recovered_action_eq_iff _ _)).
  apply bool_pair_coefficient_basis; assumption.
Qed.

(** The original selected inverse makes the coefficient action injective. *)

(** 原选定逆使系数作用单射。 *)

Lemma bool_pair_aut_action_injective (f : BoolPairAutGroup) (x y : BoolPairMonoid)
  (E : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f x ≈S
    @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f y) : x ≈S y.
Proof.
  pose (H := cocycle_aut_action_is_iso BoolPairMonoid f).
  transitivity (H.1 (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f x)).
  - symmetry. exact (fst H.2 x).
  - transitivity (H.1 (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f y)).
    + apply (func_proper H.1). exact E.
    + exact (fst H.2 y).
Qed.

(** Both basis images are nonzero and distinct; the selected inverse
    supplies the exclusion of all other native image pairs. *)

(** 两个基像非零且互异；选定逆排除其余原生像对。 *)

Lemma bool_pair_aut_basis_valid (f : BoolPairAutGroup)
  : (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (true, false) = (false, false) -> False) /\
    (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, true) = (false, false) -> False) /\
    (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (true, false) =
      @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, true) -> False).
Proof.
  assert (U : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, false) ≈S (false, false)).
  { exact (@fmap_id _ _ _ _ (isFct (CocycleRecoveredF f.1)) tt). }
  repeat split; intro E.
  - assert (K : ((true, false) : BoolPairMonoid) ≈S (false, false)).
    { apply (bool_pair_aut_action_injective f). rewrite E. symmetry. exact U. }
    destruct K as [K _]. discriminate K.
  - assert (K : ((false, true) : BoolPairMonoid) ≈S (false, false)).
    { apply (bool_pair_aut_action_injective f). rewrite E. symmetry. exact U. }
    destruct K as [_ K]. discriminate K.
  - assert (K : ((true, false) : BoolPairMonoid) ≈S (false, true)).
    { apply (bool_pair_aut_action_injective f). rewrite E. reflexivity. }
    destruct K as [K _]. discriminate K.
Qed.

(** Every actual automorphism has exactly the action of its decoded code.
    The original stored inverse is not replaced or compared. *)

(** 每个实际自同构的作用恰等于其编码的解码作用；不替换或比较原所存逆。 *)

Lemma bool_pair_aut_decode_encode (f : BoolPairAutGroup)
  : BoolPairAutDecode (BoolPairAutEncode f) ≈S f.
Proof.
  destruct (bool_pair_aut_basis_valid f) as [H1 [H2 H12]].
  destruct (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (true, false))
    as [a b] eqn:E1.
  destruct (@fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, true))
    as [c d] eqn:E2.
  destruct a, b, c, d;
    try (exfalso; apply H1; reflexivity);
    try (exfalso; apply H2; reflexivity);
    try (exfalso; apply H12; reflexivity).
  all: unfold BoolPairAutEncode; rewrite E1, E2;
    apply bool_pair_aut_basis; [rewrite E1 | rewrite E2]; split; reflexivity.
Qed.

(** Encoding depends only on the specified action equality. *)

(** 编码仅依赖指定作用相等。 *)

Global Instance bool_pair_aut_encode_proper
  : Proper (carrier_equiv BoolPairAutGroup ==> eq) BoolPairAutEncode.
Proof.
  intros f g E.
  assert (P : ∀ x y : BoolPairMonoid, x ≈S y -> x = y).
  { intros [a b] [c d] [H K]. cbn in H, K. subst. reflexivity. }
  pose proof (fst (cocycle_recovered_action_eq_iff f.1 g.1) E) as H.
  assert (E1 : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (true, false) =
    @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt g (true, false)).
  { apply P. exact (H (true, false)). }
  assert (E2 : @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt f (false, true) =
    @fmap _ _ (CocycleAutActionF BoolPairMonoid) tt tt g (false, true)).
  { apply P. exact (H (false, true)). }
  unfold BoolPairAutEncode. rewrite E1, E2. reflexivity.
Qed.

(** Two representatives are specified-equal exactly when their codes coincide. *)

(** 两个代表按指定相等相同，当且仅当其编码相同。 *)

Lemma bool_pair_aut_decode_eq_iff (c d : BoolPairAutCode)
  : (BoolPairAutDecode c ≈S BoolPairAutDecode d) ↔ c = d.
Proof.
  split.
  - intro E. pose proof (bool_pair_aut_encode_proper _ _ E) as H.
    rewrite !bool_pair_aut_encode_decode in H. exact H.
  - intro E. subst. reflexivity.
Qed.

(** Inversion exchanges the two order-three representatives and fixes the others. *)

(** 取逆交换两个三阶代表，并固定其余代表。 *)

Definition BoolPairAutCodeInv (c : BoolPairAutCode) : BoolPairAutCode
  := match c with
     | PairSwapShear => PairShearSwap
     | PairShearSwap => PairSwapShear
     | _ => c
     end.

(** This code inverse represents the original selected actual inverse map. *)

(** 此编码逆代表原选定的实际逆映射。 *)

Lemma bool_pair_aut_decode_inv (c : BoolPairAutCode)
  : BoolPairAutDecode (BoolPairAutCodeInv c) ≈S (BoolPairAutDecode c)⁻¹.
Proof. destruct c; apply bool_pair_aut_basis; split; reflexivity. Qed.

(** Classifying the inverse still agrees with the originally stored inverse map. *)

(** 对逆分类仍与原先所存的逆映射一致。 *)

Lemma bool_pair_aut_classified_inverse (f : BoolPairAutGroup)
  : BoolPairAutDecode (BoolPairAutCodeInv (BoolPairAutEncode f)) ≈S f⁻¹.
Proof.
  transitivity ((BoolPairAutDecode (BoolPairAutEncode f))⁻¹).
  - apply bool_pair_aut_decode_inv.
  - exact (@inv_proper (GroupToMonoid BoolPairAutGroup) _
      (@isInv _ _ _ (Group_hasInv BoolPairAutGroup)) _ _
      (bool_pair_aut_decode_encode f)).
Qed.

(** Code equality exactly detects the specified equality of arbitrary actual automorphisms. *)

(** 编码相等恰检测任意实际自同构的指定相等。 *)

Lemma bool_pair_aut_code_eq_iff (f g : BoolPairAutGroup)
  : (f ≈S g) ↔ BoolPairAutEncode f = BoolPairAutEncode g.
Proof.
  split; [apply bool_pair_aut_encode_proper | intro E].
  transitivity (BoolPairAutDecode (BoolPairAutEncode f)).
  - symmetry. apply bool_pair_aut_decode_encode.
  - rewrite E. apply bool_pair_aut_decode_encode.
Qed.
