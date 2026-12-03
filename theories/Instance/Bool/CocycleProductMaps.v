From Cats Require Export
  Instance.Set.Simplicial.Cocycle.ProductNaturality
  Instance.Bool.CocycleProduct.
From Cats Require Import Instance.Bool.CocycleEquivalences.

(** * Independent Boolean Coordinate Collapses

    Change exactly one coefficient and retain the other. These actual
    idempotent maps commute, but their generated homotopy classes differ. *)

(** * 独立的 Boolean 坐标塌缩

    仅改变一个系数并保留另一个。这些实际幂等映射交换，但其生成同伦类不同。 *)

(** Collapse the first coefficient and keep the second actual coordinate. *)

(** 塌缩第一系数，保留第二实际坐标。 *)

Definition BoolCocycleCollapseFirstN : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN (CocycleProductMapF BoolCollapseF (IdF : Fct B(BoolS_Monoid) _)).

(** Collapse the second coefficient and keep the first actual coordinate. *)

(** 塌缩第二系数，保留第一实际坐标。 *)

Definition BoolCocycleCollapseSecondN : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN (CocycleProductMapF (IdF : Fct B(BoolS_Monoid) _) BoolCollapseF).

(** The first operation is idempotent in specified natural equality. *)

(** 第一操作在指定自然相等下幂等。 *)

Lemma bool_cocycle_collapse_first_idempotent
  : (BoolCocycleCollapseFirstN ∘Nv BoolCocycleCollapseFirstN) ≈N BoolCocycleCollapseFirstN.
Proof. intros n c. refine {|lower := _|}. intros x y z f g. split; reflexivity. Qed.

(** The second operation is idempotent in the same equality. *)

(** 第二操作在同一相等下幂等。 *)

Lemma bool_cocycle_collapse_second_idempotent
  : (BoolCocycleCollapseSecondN ∘Nv BoolCocycleCollapseSecondN) ≈N BoolCocycleCollapseSecondN.
Proof. intros n c. refine {|lower := _|}. intros x y z f g. split; reflexivity. Qed.

(** Independent coordinate changes commute as actual maps. *)

(** 独立坐标变化作为实际映射交换。 *)

Lemma bool_cocycle_coordinate_collapses_commute
  : (BoolCocycleCollapseFirstN ∘Nv BoolCocycleCollapseSecondN) ≈N
      (BoolCocycleCollapseSecondN ∘Nv BoolCocycleCollapseFirstN).
Proof. intros n c. refine {|lower := _|}. intros x y z f g. split; reflexivity. Qed.

(** Exchange transports the first collapse to the second one. *)

(** 交换将第一塌缩运输到第二塌缩。 *)

Lemma bool_cocycle_collapse_swap
  : (BoolPairSwapN ∘Nv BoolCocycleCollapseFirstN) ≈N
      (BoolCocycleCollapseSecondN ∘Nv BoolPairSwapN).
Proof. intros n c. refine {|lower := _|}. intros x y z f g. split; reflexivity. Qed.

(** A two-coordinate triangle distinguishes the two actual operations. *)

(** 双坐标三角形区分两个实际操作。 *)

Lemma bool_cocycle_coordinate_collapses_distinct
  : ¬ BoolCocycleCollapseFirstN ≈N BoolCocycleCollapseSecondN.
Proof.
  intro E. pose proof (@func_proper _ _
    (two_cocycle_triangle_value_resp (M := BoolPairMonoid)) _ _
    (E 2 (two_cocycle_triangle_resp (M := BoolPairMonoid) (true, true)))) as K.
  change (((false, true) : BoolPairMonoid) ≈S (true, false)) in K.
  destruct K as [K _]. discriminate K.
Qed.

(** The distinction survives every generated homotopy path. *)

(** 此区别在所有生成同伦路径下保持。 *)

Lemma bool_cocycle_coordinate_collapses_not_homotopic
  : ¬ ((BoolCocycleCollapseFirstN : CocycleHomotopyMapS (M := BoolPairMonoid)
      BoolPairCocycleModel) ≈S BoolCocycleCollapseSecondN).
Proof. intro E. apply bool_cocycle_coordinate_collapses_distinct.
  exact (fst (cocycle_all_map_homotopy_iff _ _) E).
Qed.
