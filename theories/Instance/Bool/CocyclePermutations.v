From Cats Require Export Instance.Bool.CocycleSwap.
From Cats Require Import Instance.Bool.CocycleEquivalences Cat.Product.Core Cat.Isomorphism.

(** * Noncommuting Cocycle Self-Equivalences

    Two adjacent exchanges on three Boolean coefficients satisfy the braid
    and order-three relations. Triangle detection distinguishes their order.
    This supplies actual invertible maps, not a classification of all maps. *)

(** * 不交换的 Cocycle 自等价

    三个 Boolean 系数上的两个相邻交换满足辫关系及三阶关系。三角形检测
    区分其顺序。这里提供实际可逆映射，而非全部映射的分类。 *)

(** The coefficient monoid comes from the existing product category. *)

(** 系数幺半群来自已有积范畴。 *)

Definition BoolTripleMonoid
  := EndMonoid ((B(BoolS_Monoid) ×C B(BoolS_Monoid)) ×C B(BoolS_Monoid)) ((tt, tt), tt).

(** The actual three-coefficient cocycle model. *)

(** 实际三系数 cocycle 模型。 *)

Definition BoolTripleCocycleModel : Fct (Δ^op) SetCat@{Set Set _ _}
  := Z²(BoolTripleMonoid).

(** Exchange the first two coordinates. *)

(** 交换前两个坐标。 *)

Program Definition BoolTripleSwap12F : Fct B(BoolTripleMonoid) B(BoolTripleMonoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := ((snd (fst f), fst (fst f)), snd f)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [[a b] c] [[d e] f] [[H K] L]. repeat split; assumption. Qed.
Next Obligation. repeat split; reflexivity. Qed.
Next Obligation. repeat split; reflexivity. Qed.

(** Exchange the last two coordinates. *)

(** 交换后两个坐标。 *)

Program Definition BoolTripleSwap23F : Fct B(BoolTripleMonoid) B(BoolTripleMonoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := ((fst (fst f), snd f), snd (fst f))
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [[a b] c] [[d e] f] [[H K] L]. repeat split; assumption. Qed.
Next Obligation. repeat split; reflexivity. Qed.
Next Obligation. repeat split; reflexivity. Qed.

(** Each first exchange is its own inverse. *)

(** 前交换自身为逆。 *)

Lemma bool_triple_swap12_involutive (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleSwap12F tt tt (@fmap _ _ BoolTripleSwap12F tt tt x) ≈S x.
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.

(** Each last exchange is its own inverse. *)

(** 后交换自身为逆。 *)

Lemma bool_triple_swap23_involutive (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleSwap23F tt tt (@fmap _ _ BoolTripleSwap23F tt tt x) ≈S x.
Proof. destruct x as [[a b] c]. repeat split; reflexivity. Qed.

(** The actual first exchange. *)

(** 实际前交换。 *)

Definition BoolTripleSwap12N : BoolTripleCocycleModel ⇒ BoolTripleCocycleModel
  := CocycleCoefficientN BoolTripleSwap12F.

(** The actual last exchange. *)

(** 实际后交换。 *)

Definition BoolTripleSwap23N : BoolTripleCocycleModel ⇒ BoolTripleCocycleModel
  := CocycleCoefficientN BoolTripleSwap23F.

(** The first exchange retains itself as actual homotopy inverse. *)

(** 前交换保留自身为实际同伦逆。 *)

Definition bool_triple_swap12_equivalence
  : is_cocycle_homotopy_equiv BoolTripleSwap12N
  := cocycle_coefficient_inverse_homotopy_equiv BoolTripleSwap12F BoolTripleSwap12F
      bool_triple_swap12_involutive bool_triple_swap12_involutive.

(** The last exchange retains itself as actual homotopy inverse. *)

(** 后交换保留自身为实际同伦逆。 *)

Definition bool_triple_swap23_equivalence
  : is_cocycle_homotopy_equiv BoolTripleSwap23N
  := cocycle_coefficient_inverse_homotopy_equiv BoolTripleSwap23F BoolTripleSwap23F
      bool_triple_swap23_involutive bool_triple_swap23_involutive.

(** The composite keeps the reverse-order composite as its chosen inverse. *)

(** 复合保留反序复合为选定逆。 *)

Definition bool_triple_cycle_equivalence
  : is_cocycle_homotopy_equiv (BoolTripleSwap23N ∘Nv BoolTripleSwap12N)
  := cocycle_is_iso_homotopy_equiv _
      (is_iso_comp
        (cocycle_homotopy_equiv_is_iso _ bool_triple_swap12_equivalence)
        (cocycle_homotopy_equiv_is_iso _ bool_triple_swap23_equivalence)).

(** The braid relation compares actual model maps in specified equality. *)

(** 辫关系按指定相等比较实际模型映射。 *)

Lemma bool_triple_swap_braid
  : (BoolTripleSwap12N ∘Nv (BoolTripleSwap23N ∘Nv BoolTripleSwap12N)) ≈N
      (BoolTripleSwap23N ∘Nv (BoolTripleSwap12N ∘Nv BoolTripleSwap23N)).
Proof.
  intros n c. refine {|lower := _|}. intros x y z f g.
  cbn. destruct ((lower c)⟦f, g⟧₂) as [[a b] d]. repeat split; reflexivity.
Qed.

(** Applying the composite exchange three times is naturally identity. *)

(** 复合交换施加三次自然等于恒等。 *)

Lemma bool_triple_cycle_cube
  : ((BoolTripleSwap23N ∘Nv BoolTripleSwap12N) ∘Nv
      ((BoolTripleSwap23N ∘Nv BoolTripleSwap12N) ∘Nv
        (BoolTripleSwap23N ∘Nv BoolTripleSwap12N))) ≈N IdN.
Proof.
  apply (snd (cocycle_identity_action_iff _)).
  intros [[a b] d]. repeat split; reflexivity.
Qed.

(** A labelled triangle detects noncommuting actual maps. *)

(** 标记三角形检测实际映射的不交换。 *)

Lemma bool_triple_swaps_not_commute
  : ¬ ((BoolTripleSwap23N ∘Nv BoolTripleSwap12N) ≈N
      (BoolTripleSwap12N ∘Nv BoolTripleSwap23N)).
Proof.
  intro E. pose proof (@func_proper _ _
    (two_cocycle_triangle_value_resp (M := BoolTripleMonoid)) _ _
    (E 2 (two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, false), false)))) as K.
  change ((((false, false), true) : BoolTripleMonoid) ≈S ((false, true), false)) in K.
  destruct K as [[_ K] _]. discriminate K.
Qed.

(** Rigidity separates the two composite invertible generated classes. *)

(** 刚性区分两个复合可逆生成类。 *)

Lemma bool_triple_swaps_not_homotopy_commute
  : ¬ (((BoolTripleSwap23N ∘Nv BoolTripleSwap12N) :
      CocycleHomotopyMapS (M := BoolTripleMonoid) BoolTripleCocycleModel) ≈S
      (BoolTripleSwap12N ∘Nv BoolTripleSwap23N)).
Proof. intro E. apply bool_triple_swaps_not_commute.
  exact (fst (cocycle_all_map_homotopy_iff _ _) E).
Qed.
