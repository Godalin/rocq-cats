From Cats Require Export Data.Bool.CocycleSwap.
From Cats.Set.Simplicial Require Export Cocycle.Automorphisms.
From Cats Require Export Algebra.Group.Shear.
From Cats Require Import
  Algebra.Monoid.Action
  Data.Bool.Commutative
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Simplicial Require Import Cocycle.AutomorphismAction.

Local Open Scope algebra_scope.

(** * A Cocycle Automorphism Beyond Coordinate Permutations

    Boolean shear sends [(a,b)] to [(a xor b,b)]. Its inverse comes
    from the general group shear. The diagonal triangle distinguishes
    shear from both identity and swap. We leave the classification
    of the full automorphism group open. *)

(** * 超出坐标置换的 Cocycle 自同构

    Boolean 剪切将 [(a,b)] 送到 [(a xor b,b)]。
    其逆来自一般群剪切。
    对角三角形区分剪切与恒等、坐标交换。
    此处不声称完整自同构群的分类。 *)

(** Instantiate the weaker forward construction
    on the existing xor monoid. *)

(** 在已有异或幺半群上实例化较弱的正向构造。 *)

#[local]
Existing Instance BoolS_IsCommMagma.

Definition BoolPairShearF
  : Fct B(BoolPairMonoid) B(BoolPairMonoid)
  := CommMonoidShearF BoolS_AbGroup.

(** Retain the inverse supplied by the existing xor group. *)

(** 保留已有异或群提供的逆。 *)

Definition BoolPairShearInvF
  : Fct B(BoolPairMonoid) B(BoolPairMonoid)
  := CommGroupShearInvF BoolS_AbGroup.

(** The actual map is induced by the original coefficient functor. *)

(** 实际映射由原系数函子诱导。 *)

Definition BoolPairShearN
  : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN BoolPairShearF.

(** Reuse both general inverse laws to construct
    the actual inverse cylinders. *)

(** 复用两条一般逆律构造实际逆柱。 *)

Definition bool_pair_shear_equivalence
  : is_cocycle_homotopy_equiv BoolPairShearN
  := cocycle_coefficient_inverse_homotopy_equiv
       BoolPairShearF BoolPairShearInvF
       (comm_group_shear_l BoolS_AbGroup)
       (comm_group_shear_r BoolS_AbGroup).

(** Identity fixes the diagonal triangle, whereas shear does not. *)

(** 恒等固定对角三角形，而剪切不固定它。 *)

Lemma bool_pair_shear_not_identity
  : ¬ (BoolPairShearN ≈N IdN).
Proof.
  intro E.
  pose (t := two_cocycle_triangle_resp
    (M := BoolPairMonoid) (true, true)).
  pose proof (func_proper
    (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
    _ _ (E 2 t)) as K.
  destruct K as [K _]. discriminate K.
Qed.

(** The only nonidentity coordinate permutation
    also fixes that triangle. *)

(** 唯一非恒等坐标置换也固定该三角形。 *)

Lemma bool_pair_shear_not_swap
  : ¬ (BoolPairShearN ≈N BoolPairSwapN).
Proof.
  intro E.
  pose (t := two_cocycle_triangle_resp
    (M := BoolPairMonoid) (true, true)).
  pose proof (func_proper
    (two_cocycle_triangle_value_resp (M := BoolPairMonoid))
    _ _ (E 2 t)) as K.
  destruct K as [K _]. discriminate K.
Qed.

(** The existing actual automorphism group
    retains both selected inverses. *)

(** 已有实际自同构群构造保留两个选定逆。 *)

Definition BoolPairAutGroup
  : Group
  := CocycleAutGroup@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _ _ _}
       BoolPairMonoid.

(** Keep the given shear equivalence as an actual automorphism. *)

(** 将给定剪切等价保留为实际自同构。 *)

Definition BoolPairShearAut
  : BoolPairAutGroup
  := CocycleAutOfHomotopy BoolPairShearN bool_pair_shear_equivalence.

(** Keep the earlier coordinate swap with its
    original chosen inverse. *)

(** 保留较早的坐标交换及其原选定逆。 *)

Definition BoolPairSwapAut
  : BoolPairAutGroup
  := CocycleAutOfHomotopy BoolPairSwapN bool_pair_swap_equivalence.

(** The general selected reverse has the same
    native xor action as forward shear. *)

(** 一般所选反向与正向剪切具有相同原生异或作用。 *)

Lemma bool_pair_shear_inverse
  : BoolPairShearAut⁻¹ ≈S BoolPairShearAut.
Proof.
  apply (snd (cocycle_recovered_action_eq_iff _ _)).
  intros [a b]. split; reflexivity.
Qed.

(** Two shears give the unit in the actual automorphism group. *)

(** 两次剪切给出实际自同构群中的单位。 *)

Lemma bool_pair_shear_square
  : BoolPairShearAut ⋅ BoolPairShearAut ≈S 1.
Proof.
  transitivity (BoolPairShearAut⁻¹ ⋅ BoolPairShearAut).
  - rewrite bool_pair_shear_inverse. reflexivity.
  - apply inv_l.
Qed.

(** The swap-shear composite has order dividing three. *)

(** 交换与剪切的复合阶整除三。 *)

Lemma bool_pair_shear_swap_cube
  : (BoolPairShearAut ⋅ BoolPairSwapAut)
    ⋅ ((BoolPairShearAut ⋅ BoolPairSwapAut)
       ⋅ (BoolPairShearAut ⋅ BoolPairSwapAut))
    ≈S 1.
Proof.
  apply (snd (cocycle_recovered_action_eq_iff _ _)).
  intros [a b]. destruct a, b; split; reflexivity.
Qed.

(** A native coefficient separates the two multiplication orders. *)

(** 一个原生系数区分两个乘法顺序。 *)

Lemma bool_pair_shear_swap_not_commute
  : ¬ (BoolPairShearAut ⋅ BoolPairSwapAut
    ≈S BoolPairSwapAut ⋅ BoolPairShearAut).
Proof.
  intro H.
  assert (E :
    act (CocycleAutActionF BoolPairMonoid)
      (BoolPairShearAut ⋅ BoolPairSwapAut) (true, false)
    ≈S act (CocycleAutActionF BoolPairMonoid)
      (BoolPairSwapAut ⋅ BoolPairShearAut) (true, false)).
  { setoid_rewrite H. reflexivity. }
  destruct E as [E _]. discriminate E.
Qed.

(** Rigidity excludes generated homotopy to identity as well. *)

(** 刚性也排除到恒等的生成同伦。 *)

Lemma bool_pair_shear_not_homotopic_to_identity
  : ¬ ((BoolPairShearN : CocycleHomotopyMapS (M := BoolPairMonoid)
      BoolPairCocycleModel) ≈S IdN).
Proof.
  intro E. apply bool_pair_shear_not_identity.
  exact (fst (cocycle_all_map_homotopy_iff _ _) E).
Qed.

(** Rigidity also excludes the other coordinate permutation. *)

(** 同一已接收的刚性排除另一坐标置换。 *)

Lemma bool_pair_shear_not_homotopic_to_swap
  : ¬ ((BoolPairShearN : CocycleHomotopyMapS (M := BoolPairMonoid)
      BoolPairCocycleModel) ≈S BoolPairSwapN).
Proof.
  intro E. apply bool_pair_shear_not_swap.
  exact (fst (cocycle_all_map_homotopy_iff _ _) E).
Qed.
