From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Coequalizer
  Cat.RelationSpan
  Cat.RegularEpi
  Cat.RegularEpiKernelPair
  Topos.Sub
  Topos.EffectiveEquivalence.

(** * The Original Topos Quotient of a Relation Span

    Display the supplied joint-monic span using the named products. Reuse
    the original equivalence-subobject quotient, its image factor and its
    universal property. Only the displayed leg boundaries are transported. *)

(** * 关系跨度的原拓扑斯商

    使用具名积展示给定联合单态跨度，复用原等价子对象的商、像因子及泛性质，
    仅运输展示的两条腿边界。 *)

Section RelationSpanQuotient.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {R A : C} (r s : Hom R A) (J : is_jointly_monic r s)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q)).

(** The object is exactly the old quotient of the same-R Sub display. *)

(** 对象恰好是同一 R 的子对象展示之旧商。 *)

Definition RelationSpanQuotient : C := EquivalenceQuotient (RelationSpanSub r s J).

(** Keep precisely the original selected image factor. *)

(** 恰好保留原选定像因子。 *)

Definition relation_span_quotient : Hom A RelationSpanQuotient
  := equivalence_quotient (RelationSpanSub r s J).

(** Relate raw span witnesses and quotient equality by the two retained
    factor conversions; no equality of witness records is asserted. *)

(** 通过两个保留因子的转换联系原始跨度见证与商相等，不断言见证记录相等。 *)

Definition relation_span_quotient_relation {Q : C} (x y : Hom Q A)
  : relation_span r s x y
      ↔ relation_span_quotient ∘ x ≈ relation_span_quotient ∘ y.
Proof.
  pose (I := equivalence_quotient_relation (RelationSpanSub r s J)
    (relation_span_sub_equivalence r s J ER) x y).
  split.
  - intro F. exact (fst I (relation_span_pair_factor r s F)).
  - intro F. exact (pair_factor_relation_span r s (snd I F)).
Defined.

(** Transport the existing kernel candidate to the actual r/s. The object
    remains R and the old kernel mediator is read by pullback_congr. *)

(** 将已有核候选运输到实际 r/s；对象仍为 R，pullback_congr 读取旧核中介。 *)

Definition relation_span_kernel
  : is_pullback relation_span_quotient relation_span_quotient R r s.
Proof.
  apply (pullback_congr (reflexivity relation_span_quotient)
    (reflexivity relation_span_quotient)
    (@product_β1 C HP A A R r s) (@product_β2 C HP A A R r s)).
  exact (equivalence_relation_kernel (RelationSpanSub r s J)
    (relation_span_sub_equivalence r s J ER)).
Defined.

(** Repackage the original universal property as regularity of the same
    quotient. Its original displayed pair and mediator remain stored. *)

(** 将原泛性质打包为同一商的正规性；仍存储原展示对和中介。 *)

Definition relation_span_quotient_regular : is_regular_epi relation_span_quotient
  := (R; (π1 ∘ RelationSpanSub r s J; (π2 ∘ RelationSpanSub r s J;
       equivalence_quotient_universal (RelationSpanSub r s J)
         (relation_span_sub_equivalence r s J ER)))).

(** The received generic kernel descent reads that original quotient UP. *)

(** 已接收的一般核下降读取该原商泛性质。 *)

Definition relation_span_descend {Z : C} (h : Hom A Z) (L : h ∘ r ≈ h ∘ s)
  : Hom RelationSpanQuotient Z
  := regular_epi_kernel_descend relation_span_quotient_regular relation_span_kernel h L.

(** Its beta equation is inherited, not re-proved through a new UP. *)

(** 其 beta 方程直接继承，不经新的泛性质重证。 *)

Theorem relation_span_descend_beta {Z : C} (h : Hom A Z) (L : h ∘ r ≈ h ∘ s)
  : relation_span_descend h L ∘ relation_span_quotient ≈ h.
Proof. apply regular_epi_kernel_descend_beta. Qed.

(** The original quotient coequalizes the actual legs through the same descent. *)

(** 原商通过同一下降余等化实际两条腿。 *)

Definition relation_span_quotient_universal : is_coequalizer r s RelationSpanQuotient relation_span_quotient
  := regular_epi_kernel_coequalizer relation_span_quotient_regular relation_span_kernel.

End RelationSpanQuotient.
