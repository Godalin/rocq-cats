From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.RelationSpan
  Cat.RelationSpanPreservation
  Topos.Sub
  Topos.RelationSpan
  Topos.RelationSpanMap.

(** * Quotient Maps from Generalized Relation Preservation

    Evaluate preservation once at the universal span element, then reuse
    the existing quotient construction with that same factor. No relation
    arrow, naturality field or additional quotient choice is requested. *)

(** * 从广义关系保持得到商映射

    在跨度通用元素处对保持运算求值一次，然后用同一因子复用已有商构造。
    不要求另给关系箭头、自然性字段或商选择。 *)

Section PreservationQuotient.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (ES : ∀ Q : C, Equivalence (@relation_span C S B u v Q))
  (a : Hom A B)
  (V : ∀ Q (x y : Hom Q A),
    relation_span r s x y → relation_span u v (a ∘ x) (a ∘ y)).

(** Keep both original quotients and the extracted relation factor. *)

(** 保留两个原商及所提取的关系因子。 *)

Definition RelationSpanPreservationQuotientMap
  : Hom (RelationSpanQuotient r s JR) (RelationSpanQuotient u v JS)
  := RelationSpanQuotientMap r s u v JR JS ER ES a
       (RelationSpanPreservationMap r s u v a V)
       (relation_span_preservation_left r s u v a V)
       (relation_span_preservation_right r s u v a V).

(** The original quotient boundary is inherited unchanged. *)

(** 原商边界原样继承。 *)

Theorem relation_span_preservation_quotient_beta
  : RelationSpanPreservationQuotientMap ∘ relation_span_quotient r s JR
      ≈ relation_span_quotient u v JS ∘ a.
Proof. apply relation_span_quotient_map_beta. Qed.

(** Any explicit span map over the same base induces this same quotient
    arrow, without equality of preservation operations or witnesses. *)

(** 同一基底上的任何显式跨度映射均诱导同一商箭头，
    不要求保持运算或见证相等。 *)

Theorem relation_span_preservation_quotient_compare (j : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
  : RelationSpanPreservationQuotientMap
      ≈ RelationSpanQuotientMap r s u v JR JS ER ES a j F G.
Proof.
  apply relation_span_quotient_map_unique.
  exact relation_span_preservation_quotient_beta.
Qed.

End PreservationQuotient.
