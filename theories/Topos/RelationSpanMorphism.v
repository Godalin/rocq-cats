From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Isomorphism
  Cat.RelationSpan
  Cat.RelationSpanMap
  Cat.RelationSpanReflection
  Topos.Sub
  Topos.RelationSpan
  Topos.RelationSpanMap
  Topos.QuotientMorphism.

(** * Coverage and Reflection for Span Quotient Maps

    Convert actual relation factors and reuse the old quotient criteria.
    Coverage detects epimorphisms, reflection detects monomorphisms, and
    together they give a specified inverse without a base inverse. *)

(** * 跨度商映射的覆盖与反映

    转换实际关系因子并复用旧商判据。覆盖检测满态射，反映检测单态射；
    二者共同给出指定逆，无需基底逆。 *)

Section SpanQuotientCriteria.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (JR : is_jointly_monic r s) (JS : is_jointly_monic u v)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (ES : ∀ Q : C, Equivalence (@relation_span C S B u v Q))
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s).

(** Target quotient coverage supplies the original epi criterion. *)

(** 目标商覆盖给出原满态判据。 *)

Theorem relation_span_quotient_map_epi
    (E : is_epi (relation_span_quotient u v JS ∘ a))
  : is_epi (RelationSpanQuotientMap r s u v JR JS ER ES a j F G).
Proof. exact (quotient_map_epi _ _ _ _ a _ E). Qed.

(** The converse preserves the same target projection and base map. *)

(** 反向保留同一目标投影和基底映射。 *)

Theorem relation_span_quotient_map_epi_coverage
    (E : is_epi (RelationSpanQuotientMap r s u v JR JS ER ES a j F G))
  : is_epi (relation_span_quotient u v JS ∘ a).
Proof. exact (quotient_map_epi_coverage _ _ _ _ a _ E). Qed.

(** A base epi is sufficient; no splitting data is required. *)

(** 基底为满态射已足够，不要求分裂数据。 *)

Theorem relation_span_quotient_map_of_epi (E : is_epi a)
  : is_epi (RelationSpanQuotientMap r s u v JR JS ER ES a j F G).
Proof. exact (quotient_map_of_epi _ _ _ _ a _ E). Qed.

(** Monicity returns the old actual source relation factor through the
    two transparent span conversions. *)

(** 单态性通过两个透明跨度转换返回旧的实际源关系因子。 *)

Definition relation_span_quotient_map_reflect
    (M : is_mono (RelationSpanQuotientMap r s u v JR JS ER ES a j F G))
    {Q : C} (x y : Hom Q A) (N : relation_span u v (a ∘ x) (a ∘ y))
  : relation_span r s x y
  := pair_factor_relation_span r s
       (quotient_map_reflect (RelationSpanSub r s JR) (RelationSpanSub u v JS)
         (relation_span_sub_equivalence r s JR ER)
         (relation_span_sub_equivalence u v JS ES) a
         (relation_span_sub_map r s u v JR JS a j F G) M x y
         (relation_span_pair_factor u v N)).

(** Raw relation reflection supplies the old mono criterion without
    requiring monicity of the base map. *)

(** 原始关系反映给出旧单态判据，无需基底映射为单态射。 *)

Theorem relation_span_quotient_map_mono
    (V : ∀ Q (x y : Hom Q A),
      relation_span u v (a ∘ x) (a ∘ y) → relation_span r s x y)
  : is_mono (RelationSpanQuotientMap r s u v JR JS ER ES a j F G).
Proof.
  apply quotient_map_mono.
  exact (λ Q x y N, relation_span_pair_reflection r s u v a V x y N).
Qed.

(** Read the original classifier-selected inverse from coverage and
    reflection. No inverse of the base arrow is part of the input. *)

(** 从覆盖和反映读取原分类子选定逆，输入中不包含基底箭头的逆。 *)

Definition RelationSpanQuotientMapCoveredIso
    (E : is_epi (relation_span_quotient u v JS ∘ a))
    (V : ∀ Q (x y : Hom Q A),
      relation_span u v (a ∘ x) (a ∘ y) → relation_span r s x y)
  : is_iso (RelationSpanQuotientMap r s u v JR JS ER ES a j F G)
  := QuotientMapCoveredIso (RelationSpanSub r s JR) (RelationSpanSub u v JS)
       (relation_span_sub_equivalence r s JR ER)
       (relation_span_sub_equivalence u v JS ES) a
       (relation_span_sub_map r s u v JR JS a j F G) E
       (λ Q x y N, relation_span_pair_reflection r s u v a V x y N).

(** If explicit inverse-span data is also supplied, compare the two inverse
    operations by the general inverse uniqueness law, not native equality. *)

(** 若另有显式逆跨度数据，以一般逆唯一性定律比较两个逆运算，而非原生相等。 *)

Theorem relation_span_covered_inverse_compare
    (E : is_epi (relation_span_quotient u v JS ∘ a))
    (V : ∀ Q (x y : Hom Q A),
      relation_span u v (a ∘ x) (a ∘ y) → relation_span r s x y)
    (I : is_iso a) (k : Hom S R)
    (H : r ∘ k ≈ I.1 ∘ u) (K : s ∘ k ≈ I.1 ∘ v)
  : (RelationSpanQuotientMapCoveredIso E V).1
      ≈ (RelationSpanQuotientMapIso r s u v JR JS ER ES a j F G I k H K).1.
Proof.
  exact (inverse_unique _ _ _ (fst (RelationSpanQuotientMapCoveredIso E V).2)
    (snd (RelationSpanQuotientMapIso r s u v JR JS ER ES a j F G I k H K).2)).
Qed.

End SpanQuotientCriteria.
