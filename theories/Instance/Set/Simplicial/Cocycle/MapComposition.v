From Cats Require Export
  Instance.Set.Simplicial.Cocycle.Homotopy.
From Cats Require Import
  Algebra.Monoid.Core.

(** * Composition of Generated Cocycle Map Homotopies

    Precomposition and postcomposition send each natural-equality or
    actual-homotopy generator to another generator. General generated-setoid
    descent extends them to all finite paths and their reversals. *)

(** * 生成 Cocycle 映射同伦的复合

    前复合与后复合把每个自然相等或实际同伦生成元送到另一生成元。一般生成
    广集下降将它们延拓到全部有限路径及其反向。 *)

(** ** Composition Descent

    Fix a coefficient monoid and common ambient value bounds. Source
    simplicial objects are arbitrary; no Kan filling is required. *)

(** ** 复合下降

    固定系数幺半群及共同环境值上界。源单纯对象任意，不要求 Kan 填充。 *)

Section CompositionDescent.
Universes u p.
Context {M : Monoid}.
Let Z : Fct (Δ^op) SetCat@{u p _ _} := Z²(M).
Let HZ := CocycleHomotopyMapS (M := M) Z.

(** Precompose underlying maps, retaining natural equality as a path. *)

(** 预复合底层映射，将自然相等保留为路径。 *)

Program Definition cocycle_precompose_resp
    {X Y : Fct (Δ^op) SetCat@{u p _ _}} (a : X ⇒ Y)
  : Nat_SetS Y Z →r CocycleHomotopyMapS (M := M) X
  := MakeFunS_resp {|resp_func f := f ∘Nv a|}.
Next Obligation.
  intros f g E. apply cocycle_homotopy_map_eq. rewrite E. reflexivity.
Qed.

(** Descend precomposition using the actual precomposed cylinder. *)

(** 使用实际预复合柱下降前复合。 *)

Definition cocycle_homotopy_precomp_resp
    {X Y : Fct (Δ^op) SetCat@{u p _ _}} (a : X ⇒ Y)
  : CocycleHomotopyMapS (M := M) Y →r CocycleHomotopyMapS (M := M) X.
Proof.
  refine (generated_resp (cocycle_precompose_resp a) _).
  intros f g [E | H].
  - exact (func_proper (cocycle_precompose_resp a) _ _ E).
  - apply cocycle_homotopy_map_step. exact (SimplicialPreHomotopy H a).
Defined.

(** Postcompose underlying maps with a specified target endomorphism. *)

(** 以指定目标自映射后复合底层映射。 *)

Program Definition cocycle_postcompose_resp
    {X : Fct (Δ^op) SetCat@{u p _ _}} (a : Z ⇒ Z)
  : Nat_SetS X Z →r CocycleHomotopyMapS (M := M) X
  := MakeFunS_resp {|resp_func f := a ∘Nv f|}.
Next Obligation.
  intros f g E. apply cocycle_homotopy_map_eq. rewrite E. reflexivity.
Qed.

(** Descend postcomposition using the actual postcomposed cylinder. *)

(** 使用实际后复合柱下降后复合。 *)

Definition cocycle_homotopy_postcomp_resp
    {X : Fct (Δ^op) SetCat@{u p _ _}} (a : Z ⇒ Z)
  : CocycleHomotopyMapS (M := M) X →r CocycleHomotopyMapS (M := M) X.
Proof.
  refine (generated_resp (cocycle_postcompose_resp a) _).
  intros f g [E | H].
  - exact (func_proper (cocycle_postcompose_resp a) _ _ E).
  - apply cocycle_homotopy_map_step. exact (SimplicialPostHomotopy a H).
Defined.

(** Composition respects generated homotopy in both arguments. *)

(** 复合在两个参数中都保持生成同伦。 *)

Lemma cocycle_homotopy_comp_proper
  : Proper (carrier_equiv HZ ==> carrier_equiv HZ ==> carrier_equiv HZ)
      (λ g f : HZ, g ∘Nv f).
Proof.
  intros g g' Eg f f' Ef. transitivity (g ∘Nv f' : HZ).
  - exact (func_proper (cocycle_homotopy_postcomp_resp g) _ _ Ef).
  - exact (func_proper (cocycle_homotopy_precomp_resp f') _ _ Eg).
Qed.

End CompositionDescent.

(** ** The Chosen Endomorphism Monoid

    Retain actual natural transformations as values. Multiplication is
    their original composition, and only the equality is generated. *)

(** ** 选定自映射幺半群

    将实际自然变换保留为值。乘法为原有复合，只有相等是生成的。 *)

Section EndomorphismMonoid.
Universes u p.
Context (M : Monoid).
Let Z : Fct (Δ^op) SetCat@{u p _ _} := Z²(M).
Let E := CocycleHomotopyMapS (M := M) Z.

(** Select the original composition with its derived preservation law. *)

(** 选取原有复合及其导出的保持律。 *)

Program Definition cocycle_homotopy_HasMagma : HasMagma E
  := {|mul g f := g ∘Nv f|}.
Next Obligation. apply cocycle_homotopy_comp_proper. Qed.

(** Associativity is inherited from the original natural composition. *)

(** 结合律继承自原有自然复合。 *)

Program Definition cocycle_homotopy_IsSemigroup
  : @IsSemigroup E cocycle_homotopy_HasMagma
  := {|mul_assoc f g h := _|}.
Next Obligation. apply cocycle_homotopy_map_eq. intros n. apply comp_assoc. Qed.

(** The actual identity map is the selected two-sided unit. *)

(** 实际恒等映射是选定双侧单位元。 *)

Program Definition cocycle_homotopy_HasUnit
  : @HasUnit E cocycle_homotopy_HasMagma
  := {|mul_unit := IdN; isUnit := {|mul_unit_l := _; mul_unit_r := _|}|}.
Next Obligation. apply cocycle_homotopy_map_eq. intros n. apply comp_id_l. Qed.
Next Obligation. apply cocycle_homotopy_map_eq. intros n. apply comp_id_r. Qed.

(** Pack the same carrier, composition and unit using existing Minks parents. *)

(** 使用已有 Minks 父结构包装同一载体、复合及单位元。 *)

Definition CocycleHomotopyMonoid : Monoid
  := MonoidOfSemigroup
      (SemigroupOfMagma (MakeMagma E cocycle_homotopy_HasMagma)
        cocycle_homotopy_IsSemigroup) cocycle_homotopy_HasUnit.

End EndomorphismMonoid.
