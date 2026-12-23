From Cats Require Export
  Data.Bool.CocycleSphere
  Data.Bool.Nerve.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Functor.FiniteProducts
  Cat.Natural.
From Cats.Set.Category Require Import Product.
From Cats.Set.Simplicial Require Import
  Filling
  Homotopy.SphereMap.

Local Open Scope nat_scope.

(** * A Kan Product with Two Independent Boolean Coordinates

    Pair the actual cocycle model with the ordinary Boolean groupoid nerve.
    The general product filling theorem supplies its Kan choices. The nerve
    coordinate retains distinct one-simplices; a section and retraction on
    the cocycle coordinate retain its known nonzero two-sphere class.
    Neither statement identifies a general homotopy group. *)

(** * 具有两个独立布尔坐标的 Kan 积

    将实际 cocycle 模型与普通布尔群胚 nerve 配对，由一般积填充定理提供其 Kan
    选择。nerve 坐标保留不同的一维单形；cocycle 坐标上的截面及收缩保留其已知
    非零二维球面类。这两条结论均不识别一般同伦群。 *)

(** The pointwise product keeps both original specified equalities. *)

(** 点态积保留两种原有的指定相等。 *)

Definition BoolCocycleNerveProduct
  : Fct (Δ^op) SetCat@{Set Set _ _}
  := @PointwiseProductF _ _ SetCat_HasProduct BoolCocycleModel BoolVtxNerve.

(** Select every positive-dimensional horn filler, without a global instance. *)

(** 选取每个正维 horn 的填充，不设为全局实例。 *)

Definition BoolCocycleNerveProduct_HasKanFillers
  : HasKanFillers BoolCocycleNerveProduct
  := product_HasKanFillers BoolCocycleModel_HasKanFillers
      BoolVtxNerve_HasKanFillers.

(** Projection to the cocycle coordinate. *)

(** 到 cocycle 坐标的投影。 *)

Definition BoolCocycleProjectionN
  : BoolCocycleNerveProduct ⇒ BoolCocycleModel
  := PointwiseFstN (Δ^op) SetCat BoolCocycleModel BoolVtxNerve.

(** Projection to the ordinary nerve coordinate. *)

(** 到普通 nerve 坐标的投影。 *)

Definition BoolNerveProjectionN
  : BoolCocycleNerveProduct ⇒ BoolVtxNerve
  := PointwiseSndN (Δ^op) SetCat BoolCocycleModel BoolVtxNerve.

(** The nerve's unique object, presented through its tuple comparison. *)

(** 通过元组比较呈现的 nerve 唯一对象。 *)

Definition bool_nerve_product_vertex
  : BoolVtxNerve 0
  := BoolVtxComparison 0 {|lower := []S|}.

(** Include a cocycle simplex with the constant nerve simplex. *)

(** 将 cocycle 单形与常值 nerve 单形一起嵌入。 *)

Program Definition BoolCocycleSectionN
  : BoolCocycleModel ⇒ BoolCocycleNerveProduct
  := MakeNat
    {|nt n := MakeFunS_resp
        {|resp_func x :=
            (x, simplex_constant BoolVtxNerve bool_nerve_product_vertex n)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros x y H. split; [exact H |]. refine {|lower := _|}. reflexivity.
Qed.
Next Obligation.
  intros x. split; [reflexivity |]. symmetry.
  exact (simplex_constant_restrict BoolVtxNerve bool_nerve_product_vertex f).
Qed.

(** Projection after inclusion is the identity in natural equality. *)

(** 先嵌入再投影，在自然相等下为恒等。 *)

Lemma bool_cocycle_product_retract
  : (BoolCocycleProjectionN ∘Nv BoolCocycleSectionN) ≈N IdN.
Proof. intros n x. reflexivity. Qed.

(** Use the image base so that its projected cocycle base computes exactly. *)

(** 使用像基点，使其 cocycle 投影基点按计算恰好恢复。 *)

Definition bool_cocycle_nerve_base
  : BoolCocycleNerveProduct 0
  := BoolCocycleSectionN 0 (two_cocycle_simplex_unit (M := BoolS_Monoid) 0).

(** The known nonzero sphere is included with constant nerve coordinate. *)

(** 将已知非零球面与常值 nerve 坐标一起嵌入。 *)

Definition bool_cocycle_nerve_sphere
  : TwoSphereClassS BoolCocycleNerveProduct bool_cocycle_nerve_base
  := two_sphere_class_map_resp BoolCocycleSectionN
      (two_cocycle_simplex_unit (M := BoolS_Monoid) 0) bool_cocycle_sphere.

(** Projection of a hypothetical null derivation would nullify the original
    cocycle class. Descent transports the entire retained derivation. *)

(** 假设存在零化推导，其投影就会零化原 cocycle 类。下降运输整个保留推导。 *)

Lemma bool_cocycle_nerve_sphere_not_null
  : ¬ (bool_cocycle_nerve_sphere ≈S
      two_sphere_base BoolCocycleNerveProduct bool_cocycle_nerve_base).
Proof.
  intros H. apply bool_cocycle_sphere_not_null.
  pose proof (func_proper
    (two_sphere_class_map_resp BoolCocycleProjectionN bool_cocycle_nerve_base)
    _ _ H) as E.
  transitivity (two_sphere_class_map_resp BoolCocycleProjectionN
    bool_cocycle_nerve_base bool_cocycle_nerve_sphere).
  - apply two_sphere_class_eq.
    change (bool_cocycle_sphere.1 ≈S bool_cocycle_sphere.1). reflexivity.
  - transitivity (two_sphere_class_map_resp BoolCocycleProjectionN
      bool_cocycle_nerve_base
      (two_sphere_base BoolCocycleNerveProduct bool_cocycle_nerve_base)).
    + exact E.
    + exact (two_sphere_class_map_base BoolCocycleProjectionN
        bool_cocycle_nerve_base).
Qed.

(** The nonidentity nerve loop with constant cocycle coordinate. *)

(** 带常值 cocycle 坐标的非恒等 nerve 环路。 *)

Definition bool_cocycle_nerve_loop
  : BoolCocycleNerveProduct 1
  := (two_cocycle_simplex_unit 1,
      BoolVtxComparison 1 {|lower := bool_nerve_loop|}).

(** The identity nerve loop with that same cocycle coordinate. *)

(** 带同一 cocycle 坐标的恒等 nerve 环路。 *)

Definition bool_cocycle_nerve_id
  : BoolCocycleNerveProduct 1
  := (two_cocycle_simplex_unit 1,
      BoolVtxComparison 1 {|lower := bool_nerve_id|}).

(** The second projection reflects their original inequality. *)

(** 第二投影反映原有的不等。 *)

Lemma bool_cocycle_nerve_loop_not_id
  : ¬ (bool_cocycle_nerve_loop ≈S bool_cocycle_nerve_id).
Proof.
  intros H. apply bool_vertex_loop_not_id.
  exact (func_proper (BoolNerveProjectionN 1) _ _ H).
Qed.

(** The reverse composite forgets the nontrivial nerve loop. Thus the
    retraction used here is genuinely weaker than a natural isomorphism. *)

(** 反向复合忘却非平凡 nerve 环路。因此，这里的收缩确实弱于自然同构。 *)

Lemma bool_cocycle_product_section_not_inverse
  : ¬ ((BoolCocycleSectionN ∘Nv BoolCocycleProjectionN) ≈N IdN).
Proof.
  intros H.
  destruct (H 1 bool_cocycle_nerve_loop) as [HC HN].
  pose proof (func_proper (VtxMonoidN 1) _ _ HN) as E.
  pose proof (lower E fin_first) as K.
  change (false = true) in K. discriminate K.
Qed.
