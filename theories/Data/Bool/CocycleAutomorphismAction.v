From Cats.Set.Simplicial Require Export Cocycle.AutomorphismAction.
From Cats Require Export Data.Bool.CocycleAutomorphisms.
From Cats.Set.Category Require Import Core.

Local Open Scope algebra_scope.

(** * Faithful Coordinate Action of Actual Automorphisms

    The target is the original three-Boolean coefficient setoid, not the
    automorphism set. Adjacent swaps and their composite read coordinates
    natively; faithfulness covers every actual automorphism. *)

(** * 实际自同构的忠实坐标作用

    目标是原来的三 Boolean 系数广集，而非自同构集合。相邻交换及其复合
    原生读取坐标；忠实性涵盖每个实际自同构。 *)

(** The general action specializes to the existing model and group. *)

(** 一般作用特化到已有模型及群。 *)

Definition BoolTripleAutActionF : Fct B(BoolTripleAutGroup) SetCat@{Set Set _ _}
  := CocycleAutActionF BoolTripleMonoid.

(** Every actual automorphism is detected by its coefficient action. *)

(** 每个实际自同构均可由其系数作用检测。 *)

Definition bool_triple_aut_action_faithful : is_faithful BoolTripleAutActionF
  := cocycle_aut_action_faithful BoolTripleMonoid.

(** The first generator exchanges the first two original coefficients. *)

(** 第一生成元交换前两个原系数。 *)

Lemma bool_triple_action_swap12 (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap12Aut x ≈S
      ((snd (fst x), fst (fst x)), snd x).
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.

(** The second generator exchanges the last two original coefficients. *)

(** 第二生成元交换后两个原系数。 *)

Lemma bool_triple_action_swap23 (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap23Aut x ≈S
      ((fst (fst x), snd x), snd (fst x)).
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.

(** The composite acts by a three-cycle in the selected multiplication order. *)

(** 复合按选定乘法顺序以三轮换作用。 *)

Lemma bool_triple_action_cycle (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt (BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut) x ≈S
      ((snd (fst x), snd x), fst (fst x)).
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.

(** Its selected inverse reads the reverse cycle without choosing preimages. *)

(** 其选定逆读取反向轮换，不选择原像。 *)

Lemma bool_triple_action_cycle_inv (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt
      (BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut
        : BoolTripleAutGroup)⁻¹ x
    ≈S ((snd x, fst (fst x)), snd (fst x)).
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.
