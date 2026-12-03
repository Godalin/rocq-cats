From Cats Require Export
  Instance.Set.Simplicial.Cocycle.Automorphisms
  Instance.Bool.CocyclePermutations.
From Cats Require Import Algebra.Monoid.Commutative.

Local Open Scope algebra_scope.

(** * A Noncommutative Group of Actual Cocycle Automorphisms

    Lift the existing adjacent swaps with their specified inverses into
    the existing endomorphism group. All group laws are inherited. The
    model exhibits noncommutativity, not a classification of the full group. *)

(** * 实际 Cocycle 自同构的非交换群

    将已有相邻交换及其指定逆提升到已有自态射群，所有群律均继承而来。
    此模型展示非交换性，并非完整群的分类。 *)

(** Fix the existing three-Boolean model with its actual maps. *)

(** 固定已有三 Boolean 模型及其实际映射。 *)

Definition BoolTripleAutGroup : Group
  := CocycleAutGroup@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _ _ _} BoolTripleMonoid.

(** The first generator retains its supplied inverse. *)

(** 第一生成元保留其给定逆。 *)

Definition BoolTripleSwap12Aut : BoolTripleAutGroup
  := CocycleAutOfHomotopy BoolTripleSwap12N bool_triple_swap12_equivalence.

(** The second generator retains its supplied inverse. *)

(** 第二生成元保留其给定逆。 *)

Definition BoolTripleSwap23Aut : BoolTripleAutGroup
  := CocycleAutOfHomotopy BoolTripleSwap23N bool_triple_swap23_equivalence.

(** The first chosen inverse has the same actual map as its generator. *)

(** 第一选定逆与其生成元有同一实际映射。 *)

Lemma bool_triple_aut12_inverse : BoolTripleSwap12Aut⁻¹ ≈S BoolTripleSwap12Aut.
Proof. reflexivity. Qed.

(** The second chosen inverse has the same actual map as its generator. *)

(** 第二选定逆与其生成元有同一实际映射。 *)

Lemma bool_triple_aut23_inverse : BoolTripleSwap23Aut⁻¹ ≈S BoolTripleSwap23Aut.
Proof. reflexivity. Qed.

(** The existing actual braid relation holds in the automorphism group. *)

(** 已有实际辫关系在自同构群中成立。 *)

Lemma bool_triple_aut_braid
  : BoolTripleSwap12Aut ⋅ (BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut) ≈S
      BoolTripleSwap23Aut ⋅ (BoolTripleSwap12Aut ⋅ BoolTripleSwap23Aut).
Proof. exact bool_triple_swap_braid. Qed.

(** The existing composite cube law holds with the chosen group unit. *)

(** 已有复合三次关系对选定群单位成立。 *)

Lemma bool_triple_aut_cycle_cube
  : (BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut) ⋅
      ((BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut) ⋅
        (BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut)) ≈S 1.
Proof. exact bool_triple_cycle_cube. Qed.

(** The actual triangle counterexample distinguishes the two group products. *)

(** 实际三角形反例区分两种群乘积。 *)

Lemma bool_triple_aut_not_commute
  : ¬ (BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut ≈S
      BoolTripleSwap12Aut ⋅ BoolTripleSwap23Aut).
Proof. exact bool_triple_swaps_not_commute. Qed.

(** Consequently the full actual automorphism group is not commutative. *)

(** 因而完整实际自同构群不交换。 *)

Lemma bool_triple_aut_not_commutative : ¬ IsCommMagma BoolTripleAutGroup.
Proof.
  intro H. apply bool_triple_aut_not_commute.
  exact (@mul_comm _ _ H BoolTripleSwap23Aut BoolTripleSwap12Aut).
Qed.
