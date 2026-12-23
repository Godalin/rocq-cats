From Cats Require Export
  Cat.Profunctor.Promonad.Functor
  Cat.Profunctor.Promonad.Arrow.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope computation_scope.
Local Open Scope ob_scope.

(** * The Operational Promonad of an Arrow

    Keep the supplied Arrow and its computation category. Reindexed Hom
    already supplies operations; the original fixed-context functor supplies
    strength naturality. No coend or cartesian assumption is used. *)

(** * Arrow 的运算 Promonad

    保留给定 Arrow 及其计算范畴。重索引 Hom 已提供运算，原固定上下文函子
    提供强度自然性。不使用 coend 或笛卡尔假设。 *)

Section ArrowOperations.
Universes u p.
Context {C K : Cat} (MC : HasMonoidal C) (A : @Arrow C K MC).
Let P : Fct ((C^op) ×C C) (SetCat@{u p _ _}) := FctHomProf A A.

(** The original context action on the original arrow, with explicit lifting. *)

(** 原箭头上的原上下文作用，保持显式提升。 *)

Program Definition ArrowProfStrengthN (Z : C)
  : P ⇒ ProfContext (MC := MC) P Z
  := MakeNat
    {|nt XY := MakeFunS_resp
        {|resp_func f := {|lower := context[A; Z; lower f]|}|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros f g E. refine {|lower := _|}.
  exact (arrow_context_proper A
    (HasArrow := Arrow_hasArrow A) Z _ _ (lower E)).
Qed.
Next Obligation.
  intros k. refine {|lower := _|}. cbn.
  rewrite !arrow_context_comp, !arrow_context_arr.
  unfold tensor_map. rewrite !tensor_sequence_left. reflexivity.
Qed.

(** All coherence equations retain the specified pure boundary arrows. *)

(** 全部相干方程保留指定纯边界箭头。 *)

Program Definition ArrowProfStrength : HasProfStrength (MC := MC) P
  := {|prof_strengthN Z := ArrowProfStrengthN Z|}.
Next Obligation.
  intros f. refine {|lower := _|}. cbn.
  rewrite !fmap_id, comp_id_l, comp_id_r.
  symmetry.
  exact (arrow_context_natural A
    (HasArrow := Arrow_hasArrow A) (lower f) h).
Qed.
Next Obligation.
  intros f. refine {|lower := _|}. cbn.
  rewrite !fmap_id, comp_id_l, comp_id_r.
  exact (arrow_context_unit A (HasArrow := Arrow_hasArrow A) (lower f)).
Qed.
Next Obligation.
  intros f. refine {|lower := _|}. cbn.
  rewrite !fmap_id, comp_id_l, comp_id_r.
  symmetry.
  exact (@arrow_context_assoc C K MC A
    (Arrow_hasArrow A) X Y Z W (lower f)).
Qed.

(** Strength preserves the same pure images and target composition. *)

(** 强度保持同一纯函子像及目标复合。 *)

Program Definition ArrowPromonadIsStrength
  : IsPromonadStrength MC (FctHasPromonadOps A) ArrowProfStrength
  :=
  {|promonad_strength_pure X Y Z f := _
  ; promonad_strength_seq X Y W Z x y := _
  |}.
Next Obligation.
  refine {|lower := _|}.
  transitivity (fmap A (id[Z] ⊗ f)).
  - exact (arrow_context_arr A (HasArrow := Arrow_hasArrow A) Z f).
  - unfold tensor_map. rewrite tensor_sequence_left. reflexivity.
Qed.
Next Obligation.
  refine {|lower := _|}.
  exact (arrow_context_comp A
    (HasArrow := Arrow_hasArrow A) Z (lower y) (lower x)).
Qed.

(** Returning to an Arrow retains the lifted original pure and context
    operations. Its computation category compares with the existing
    object-indexed one by the general raising and lowering isomorphisms. *)

(** 返回 Arrow 保留提升后的原纯运算及上下文运算。其计算范畴通过一般升降
    同构与已有对象索引范畴比较。 *)

Definition ArrowPromonadRoundTrip
  : @Arrow C (PromonadCompCat P (FctHasPromonadOps A)) MC
  := ArrowOfPromonadOps MC P (FctHasPromonadOps A)
      ArrowProfStrength ArrowPromonadIsStrength.

(** Pure lifting lowers to the original selected functor image. *)

(** 纯提升降低为原选定函子像。 *)

Lemma arrow_promonad_round_trip_pure {X Y : C} (f : Hom X Y)
  : lower (@fmap C _ ArrowPromonadRoundTrip X Y f) ≈ fmap A f.
Proof. reflexivity. Qed.

(** Context extension lowers to the original selected context action. *)

(** 上下文扩展降低为原选定上下文作用。 *)

Lemma arrow_promonad_round_trip_context {X Y : C} (Z : C) (f : P (X,Y))
  : lower (context[ArrowPromonadRoundTrip; Z; f]) ≈
      context[A; Z; lower f].
Proof. reflexivity. Qed.

End ArrowOperations.
