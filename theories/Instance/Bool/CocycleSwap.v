From Cats Require Export Instance.Set.Simplicial.Cocycle.InverseCriterion.
From Cats Require Import Instance.Bool.CocycleEquivalences Cat.Product.Core.

(** * A Nonidentity Cocycle Self-Equivalence

    Exchange two Boolean coefficients. The chosen reverse functor is the
    same swap, and its actual model inverse retains that choice. *)

(** * 非恒等 Cocycle 自等价

    交换两个 Boolean 系数。选定反向函子仍为同一交换，实际模型逆保留此选择。 *)

(** The endomorphism monoid of the product one-object category. *)

(** 积单对象范畴的自态射幺半群。 *)

Definition BoolPairMonoid := EndMonoid (B(BoolS_Monoid) ×C B(BoolS_Monoid)) (tt, tt).

(** Its actual cocycle simplicial model. *)

(** 其实际 cocycle 单纯模型。 *)

Definition BoolPairCocycleModel : Fct (Δ^op) SetCat@{Set Set _ _} := Z²(BoolPairMonoid).

(** Swap the two selected coefficient coordinates. *)

(** 交换两个选定系数坐标。 *)

Program Definition BoolPairSwapF : Fct B(BoolPairMonoid) B(BoolPairMonoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (snd f, fst f)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [a b] [c d] [H K]. split; [exact K | exact H]. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

(** Swapping twice returns both coefficients in their specified equality. *)

(** 交换两次按指定相等返回两个系数。 *)

Lemma bool_pair_swap_involutive (x : BoolPairMonoid)
  : @fmap _ _ BoolPairSwapF tt tt (@fmap _ _ BoolPairSwapF tt tt x) ≈S x.
Proof. destruct x. split; reflexivity. Qed.

(** The actual swap map, not just its homotopy class. *)

(** 实际交换映射，而不仅是其同伦类。 *)

Definition BoolPairSwapN : BoolPairCocycleModel ⇒ BoolPairCocycleModel
  := CocycleCoefficientN BoolPairSwapF.

(** The swap is its own chosen inverse, with both actual cylinders. *)

(** 交换自身为选定逆，并带有两份实际柱。 *)

Definition bool_pair_swap_equivalence : is_cocycle_homotopy_equiv BoolPairSwapN
  := cocycle_coefficient_inverse_homotopy_equiv BoolPairSwapF BoolPairSwapF
      bool_pair_swap_involutive bool_pair_swap_involutive.

(** An asymmetric triangle detects that swap is not naturally identity. *)

(** 非对称三角形检测交换并非自然等于恒等。 *)

Lemma bool_pair_swap_not_identity : ¬ BoolPairSwapN ≈N IdN.
Proof.
  intro E. pose proof (@func_proper _ _
    (two_cocycle_triangle_value_resp (M := BoolPairMonoid)) _ _
    (E 2 (two_cocycle_triangle_resp (M := BoolPairMonoid) (true, false)))) as K.
  change (((false, true) : BoolPairMonoid) ≈S (true, false)) in K.
  destruct K as [K _]. discriminate K.
Qed.

(** Rigidity also excludes every generated path from swap to identity. *)

(** 刚性也排除从交换到恒等的所有生成路径。 *)

Lemma bool_pair_swap_not_homotopic
  : ¬ ((BoolPairSwapN : CocycleHomotopyMapS (M := BoolPairMonoid)
      BoolPairCocycleModel) ≈S IdN).
Proof. intro E. apply bool_pair_swap_not_identity.
  exact (fst (cocycle_all_map_homotopy_iff _ _) E).
Qed.
