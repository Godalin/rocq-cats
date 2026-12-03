From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.RelationSpan
  Cat.RelationSpanMap
  Topos.Sub
  Topos.EffectiveEquivalence
  Topos.QuotientMap
  Topos.RelationSpan.

(** * Induced Maps of the Original Span Quotients

    Use the actual relation-object arrow as preservation evidence for the
    old quotient-map construction. No relation category, functor or new
    quotient choice is introduced. *)

(** * 原跨度商的诱导映射

    将实际关系对象箭头用作旧商映射构造的保持见证，不引入关系范畴、函子或新的商选择。 *)

Section SpanQuotientMap.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (ES : ∀ Q : C, Equivalence (@relation_span C S B u v Q))
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s).

(** Keep the old quotient map with the same given relation factor. *)

(** 保留具有同一给定关系因子的旧商映射。 *)

Definition RelationSpanQuotientMap
  : Hom (RelationSpanQuotient r s JR) (RelationSpanQuotient u v JS)
  := QuotientMap (RelationSpanSub r s JR) (RelationSpanSub u v JS)
       (relation_span_sub_equivalence r s JR ER)
       (relation_span_sub_equivalence u v JS ES) a
       (relation_span_sub_map r s u v JR JS a j F G).

(** The original quotient projections commute with the given base map. *)

(** 原商投影与给定基底映射交换。 *)

Theorem relation_span_quotient_map_beta
  : RelationSpanQuotientMap ∘ relation_span_quotient r s JR
      ≈ relation_span_quotient u v JS ∘ a.
Proof. apply quotient_map_beta. Qed.

(** The given projection boundary uniquely determines the map. *)

(** 给定投影边界唯一确定该映射。 *)

Theorem relation_span_quotient_map_unique
    (d : Hom (RelationSpanQuotient r s JR) (RelationSpanQuotient u v JS))
    (D : d ∘ relation_span_quotient r s JR ≈ relation_span_quotient u v JS ∘ a)
  : d ≈ RelationSpanQuotientMap.
Proof. exact (quotient_map_unique _ _ _ _ a _ d D). Qed.

(** An explicit inverse base map and reverse relation map retain the old
    reverse quotient map as specified inverse. *)

(** 显式逆基底映射与反向关系映射将旧反向商映射保留为指定逆。 *)

Definition RelationSpanQuotientMapIso (I : is_iso a) (k : Hom S R)
    (H : r ∘ k ≈ I.1 ∘ u) (K : s ∘ k ≈ I.1 ∘ v)
  : is_iso RelationSpanQuotientMap
  := QuotientMapIso (RelationSpanSub r s JR) (RelationSpanSub u v JS)
       (relation_span_sub_equivalence r s JR ER)
       (relation_span_sub_equivalence u v JS ES) a I
       (relation_span_sub_map r s u v JR JS a j F G)
       (relation_span_sub_map u v r s JS JR I.1 k H K).

End SpanQuotientMap.

(** ** Laws without Equality of Witness Records

    The old quotient-map laws compare independent relation factors and
    equivalence witnesses. Apply them to the same displayed spans. *)

(** ** 不使用见证记录相等的定律

    旧商映射定律比较独立关系因子与等价见证；将其应用于同一展示跨度。 *)

Section SpanQuotientMapLaws.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (ES : ∀ Q : C, Equivalence (@relation_span C S B u v Q)).

(** Base Hom equality suffices even for independent relation arrows,
    commuting proofs and equivalence operations. *)

(** 即使关系箭头、交换证明与等价运算独立，基底 Hom 相等仍然足够。 *)

Theorem relation_span_quotient_map_congr
    (ER' : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
    (ES' : ∀ Q : C, Equivalence (@relation_span C S B u v Q))
    (a a' : Hom A B) (j j' : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
    (F' : u ∘ j' ≈ a' ∘ r) (G' : v ∘ j' ≈ a' ∘ s) (H : a ≈ a')
  : RelationSpanQuotientMap r s u v JR JS ER ES a j F G
      ≈ RelationSpanQuotientMap r s u v JR JS ER' ES' a' j' F' G'.
Proof. apply quotient_map_congr. exact H. Qed.

(** Composite raw maps and composite displayed factors yield the same
    quotient arrow by the old congruence and composition laws. *)

(** 复合原始映射与复合展示因子通过旧保相等律及复合律给出同一商箭头。 *)

Theorem relation_span_quotient_map_comp {T D : C} (p q : Hom T D)
    (JT : is_jointly_monic p q)
    (ET : ∀ Q : C, Equivalence (@relation_span C T D p q Q))
    (a : Hom A B) (b : Hom B D) (j : Hom R S) (k : Hom S T)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
    (H : p ∘ k ≈ b ∘ u) (I : q ∘ k ≈ b ∘ v)
  : RelationSpanQuotientMap r s p q JR JT ER ET (b ∘ a) (k ∘ j)
      (relation_span_comp_boundary r u p a b j k F H)
      (relation_span_comp_boundary s v q a b j k G I)
      ≈ RelationSpanQuotientMap u v p q JS JT ES ET b k H I
        ∘ RelationSpanQuotientMap r s u v JR JS ER ES a j F G.
Proof.
  transitivity (QuotientMap (RelationSpanSub r s JR) (RelationSpanSub p q JT)
    (relation_span_sub_equivalence r s JR ER) (relation_span_sub_equivalence p q JT ET)
    (b ∘ a) (quotient_relation_comp (RelationSpanSub r s JR)
      (RelationSpanSub u v JS) (RelationSpanSub p q JT) a b
      (relation_span_sub_map r s u v JR JS a j F G)
      (relation_span_sub_map u v p q JS JT b k H I))).
  - apply quotient_map_congr. reflexivity.
  - apply quotient_map_comp.
Qed.

End SpanQuotientMapLaws.

(** Identity span maps give identity quotient arrows, by the old laws. *)

(** 恒等跨度映射由旧定律给出恒等商箭头。 *)

Theorem relation_span_quotient_map_id {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
    `{HP : !HasProduct C} `{HX : !HasExponential HP} {R A : C}
    (r s : Hom R A) (J : is_jointly_monic r s)
    (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  : RelationSpanQuotientMap r s r s J J ER ER id[A] id[R]
      (relation_span_id_boundary r) (relation_span_id_boundary s)
      ≈ id[RelationSpanQuotient r s J].
Proof.
  transitivity (QuotientMap (RelationSpanSub r s J) (RelationSpanSub r s J)
    (relation_span_sub_equivalence r s J ER) (relation_span_sub_equivalence r s J ER)
    id[A] (quotient_relation_id (RelationSpanSub r s J))).
  - apply quotient_map_congr. reflexivity.
  - apply quotient_map_id.
Qed.
