From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Product.Core.

(** * Relations Presented by Actual Spans

    Joint monicity and generalized relation witnesses use only the two
    supplied arrows. Products enter only when displaying the span as a Sub. *)

(** * 由实际跨度展示的关系

    联合单态性和广义关系见证仅使用给定的两条箭头；只有展示为子对象时才引入积。 *)

Definition is_jointly_monic {C : Cat} {R A B : C}
    (r : Hom R A) (s : Hom R B) : Type
  := ∀ (Q : C) (x y : Hom Q R),
      r ∘ x ≈ r ∘ y → s ∘ x ≈ s ∘ y → x ≈ y.

(** Keep an actual common factor into the original relation object. *)

(** 保留进入原关系对象的实际共同因子。 *)

Definition relation_span {C : Cat} {R A : C} (r s : Hom R A)
    {Q : C} (x y : Hom Q A) : Type
  := ∃ k : Hom Q R, (r ∘ k ≈ x) ∧ (s ∘ k ≈ y).

(** Equal endpoints transport the equations, not the stored factor. *)

(** 相等端点运输方程，不改变所存因子。 *)

Definition relation_span_congr {C : Cat} {R A Q : C} (r s : Hom R A)
    {x x' y y' : Hom Q A} (F : x ≈ x') (G : y ≈ y')
    (M : relation_span r s x y) : relation_span r s x' y'.
Proof.
  exists M.1. destruct M as [k [K1 K2]]. split.
  - transitivity x; assumption.
  - transitivity y; assumption.
Defined.

(** Respectfulness is derived from the two equations, with no extra field. *)

(** 保相等性由两个方程导出，不增加字段。 *)

Global Instance relation_span_proper {C : Cat} {R A Q : C} (r s : Hom R A)
  : Proper (HomEq ==> HomEq ==> iffT) (@relation_span C R A r s Q).
Proof.
  intros x x' F y y' G. split.
  - exact (relation_span_congr r s F G).
  - exact (relation_span_congr r s (symmetry F) (symmetry G)).
Qed.

(** Precomposition retains the original factor followed by the given arrow. *)

(** 预合成保留原因子与给定箭头的复合。 *)

Definition relation_span_subst {C : Cat} {R A Q D : C} (r s : Hom R A)
    {x y : Hom Q A} (M : relation_span r s x y) (a : Hom D Q)
  : relation_span r s (x ∘ a) (y ∘ a).
Proof.
  exists (M.1 ∘ a). destruct M as [k [K1 K2]].
  split; rewrite <- comp_assoc; [exact (comp_r a K1) | exact (comp_r a K2)].
Defined.

(** ** Display in a Given Product

    Fix only binary products. The two factor conversions keep the same
    original factor, and joint monicity supplies the existing Mono/Sub views. *)

(** ** 在给定积中展示

    仅固定二元积。两个方向的因子转换保留同一原因子，联合单态性给出现有单态射及子对象视图。 *)

Section RelationSpanProduct.
Context {C : Cat} `{HP : !HasProduct C} {R A : C} (r s : Hom R A).

(** A span witness factors the endpoint pair through the displayed pair. *)

(** 跨度见证将端点对经过展示对分解。 *)

Definition relation_span_pair_factor {Q : C} {x y : Hom Q A}
    (M : relation_span r s x y) : is_factored_through ⟨r,s⟩ ⟨x,y⟩.
Proof.
  exists M.1. destruct M as [k [K1 K2]].
  change (⟨x,y⟩ ≈ ⟨r,s⟩ ∘ k).
  rewrite product_comp_r, K1, K2. reflexivity.
Defined.

(** A displayed pair factor yields the same factor into the original R. *)

(** 展示对的因子给出进入原 R 的同一因子。 *)

Definition pair_factor_relation_span {Q : C} {x y : Hom Q A}
    (M : is_factored_through ⟨r,s⟩ ⟨x,y⟩) : relation_span r s x y.
Proof.
  exists M.1. destruct M as [k K]. split.
  - pose (F := comp_l (π1 : Hom (A × A) A) K).
    rewrite <- comp_assoc, !product_β1 in F. symmetry. exact F.
  - pose (F := comp_l (π2 : Hom (A × A) A) K).
    rewrite <- comp_assoc, !product_β2 in F. symmetry. exact F.
Defined.

(** Joint monicity proves the pair monic; it is not another input field. *)

(** 联合单态性证明配对为单态射，不要求另一个输入字段。 *)

Theorem relation_span_pair_mono (J : is_jointly_monic r s) : is_mono ⟨r,s⟩.
Proof.
  intros Q x y F. apply J.
  - pose (G := comp_l (π1 : Hom (A × A) A) F).
    rewrite <- !comp_assoc, !product_β1 in G. exact G.
  - pose (G := comp_l (π2 : Hom (A × A) A) F).
    rewrite <- !comp_assoc, !product_β2 in G. exact G.
Qed.

(** The Mono view keeps precisely the supplied pair. *)

(** 单态射视图恰好保留给定配对。 *)

Program Definition RelationSpanMono (J : is_jointly_monic r s) : R ↣ (A × A)
  := MakeMono ⟨r,s⟩ {|mor_mono := _|}.
Next Obligation. exact (relation_span_pair_mono J). Qed.

(** The Sub view stores exactly the original relation object. *)

(** 子对象视图恰好存储原关系对象。 *)

Program Definition RelationSpanSub (J : is_jointly_monic r s) : Sub (A × A)
  := {|sub := R; sub_mono := RelationSpanMono J|}.

(** Transport equivalence operations by the two actual factor conversions.
    Keep this data transparent so relation-factor consumers can compute. *)

(** 经两个实际因子转换运输等价运算；数据保持透明，使关系因子消费者能够计算。 *)

Definition relation_span_sub_equivalence (J : is_jointly_monic r s)
    (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  : ∀ Q : C, Equivalence
      (λ x y : Hom Q A, is_factored_through (RelationSpanSub J) ⟨x,y⟩).
Proof.
  intro Q. destruct (ER Q) as [Ref Sym Trans]. split.
  - intro x. exact (relation_span_pair_factor (Ref x)).
  - intros x y F.
    exact (relation_span_pair_factor (Sym x y (pair_factor_relation_span F))).
  - intros x y z F G.
    exact (relation_span_pair_factor (Trans x y z
      (pair_factor_relation_span F) (pair_factor_relation_span G))).
Defined.

End RelationSpanProduct.
