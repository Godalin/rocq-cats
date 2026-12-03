From Cats Require Import
  Cat.Core
  Cat.RelationSpan
  Cat.RelationSpanMap.

(** * Representing Generalized Relation Preservation

    Evaluate a supplied preservation operation at the original span legs.
    Target joint monicity, when available, derives every comparison below;
    no naturality or equality of preservation witnesses is required. *)

(** * 广义关系保持的表示

    在原跨度两边上求值给定的保持运算。若目标联合单态，则下列比较皆可导出；
    不要求额外自然性或保持见证相等。 *)

Section SpanPreservation.
Context {C : Cat} {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (a : Hom A B)
  (V : ∀ Q (x y : Hom Q A),
    relation_span r s x y → relation_span u v (a ∘ x) (a ∘ y)).

(** The universal element uses the identity of the original relation object. *)

(** 通用元素使用原关系对象的恒等箭头。 *)

Definition relation_span_generic : relation_span r s r s.
Proof. exists id[R]. split; apply comp_id_r. Defined.

(** Extract precisely the factor selected at the universal element. *)

(** 恰好提取在通用元素处选定的因子。 *)

Definition RelationSpanPreservationMap : Hom R S
  := (V R r s relation_span_generic).1.

(** The first leg square is the first stored boundary, without new choice. *)

(** 第一边方形就是所存第一边界，不作新选择。 *)

Definition relation_span_preservation_left
  : u ∘ RelationSpanPreservationMap ≈ a ∘ r
  := fst (V R r s relation_span_generic).2.

(** The second leg square retains the second stored boundary. *)

(** 第二边方形保留所存第二边界。 *)

Definition relation_span_preservation_right
  : v ∘ RelationSpanPreservationMap ≈ a ∘ s
  := snd (V R r s relation_span_generic).2.

(** ** Representation and Derived Naturality

    Fix joint monicity only of the target span. Comparisons concern actual
    factors, not preservation functions or their dependent witness records. *)

(** ** 表示与导出的自然性

    仅固定目标跨度的联合单态性。比较实际因子，而非保持函数或其依赖见证记录。 *)

Context (J : is_jointly_monic u v).

(** Every supplied result agrees with mapping by the extracted arrow. *)

(** 每个给定结果均与通过提取箭头映射的结果相等。 *)

Theorem relation_span_preservation_represents {Q : C} {x y : Hom Q A}
    (M : relation_span r s x y)
  : (V Q x y M).1 ≈ RelationSpanPreservationMap ∘ M.1.
Proof.
  apply J.
  - rewrite <- comp_assoc, relation_span_preservation_left, comp_assoc, (fst M.2).
    exact (fst (V Q x y M).2).
  - rewrite <- comp_assoc, relation_span_preservation_right, comp_assoc, (snd M.2).
    exact (snd (V Q x y M).2).
Qed.

(** Precomposition compatibility follows rather than being an input law. *)

(** 预合成相容性由此导出，而非输入定律。 *)

Theorem relation_span_preservation_subst {Q D : C} {x y : Hom Q A}
    (M : relation_span r s x y) (b : Hom D Q)
  : (V D (x ∘ b) (y ∘ b) (relation_span_subst r s M b)).1
      ≈ (V Q x y M).1 ∘ b.
Proof.
  rewrite !relation_span_preservation_represents.
  symmetry. exact (comp_assoc RelationSpanPreservationMap M.1 b).
Qed.

(** Any arrow with the two squares is the same representing arrow. *)

(** 任何具有这两个方形的箭头均为同一表示箭头。 *)

Theorem relation_span_preservation_unique (j : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
  : RelationSpanPreservationMap ≈ j.
Proof.
  apply J; [rewrite relation_span_preservation_left, F
    | rewrite relation_span_preservation_right, G]; reflexivity.
Qed.

End SpanPreservation.

(** Extracting from the operation induced by a map recovers that same map,
    using only the category unit law and no joint monicity. *)

(** 从映射诱导的运算提取会恢复同一映射，仅用范畴单位律，不要求联合单态性。 *)

Theorem relation_span_preservation_map_recover {C : Cat} {R A S B : C}
    (r s : Hom R A) (u v : Hom S B) (a : Hom A B) (j : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
  : RelationSpanPreservationMap r s u v a
      (λ Q x y M, relation_span_map r s u v a j F G M) ≈ j.
Proof. exact (comp_id_r j). Qed.

(** Identity preservation extracts the original relation identity. *)

(** 恒等保持提取原关系恒等箭头。 *)

Theorem relation_span_preservation_id {C : Cat} {R A : C}
    (r s : Hom R A) (J : is_jointly_monic r s)
    (V : ∀ Q (x y : Hom Q A),
      relation_span r s x y → relation_span r s (id[A] ∘ x) (id[A] ∘ y))
  : RelationSpanPreservationMap r s r s id[A] V ≈ id[R].
Proof.
  apply (relation_span_preservation_unique r s r s id[A] V J);
    apply relation_span_id_boundary.
Qed.

(** Composite preservation extracts the composite of the extracted arrows. *)

(** 复合保持提取两个表示箭头的复合。 *)

Theorem relation_span_preservation_comp {C : Cat} {R A S B T D : C}
    (r s : Hom R A) (u v : Hom S B) (p q : Hom T D)
    (a : Hom A B) (b : Hom B D) (J : is_jointly_monic p q)
    (V : ∀ Q (x y : Hom Q A),
      relation_span r s x y → relation_span u v (a ∘ x) (a ∘ y))
    (W : ∀ Q (x y : Hom Q B),
      relation_span u v x y → relation_span p q (b ∘ x) (b ∘ y))
    (U : ∀ Q (x y : Hom Q A),
      relation_span r s x y → relation_span p q ((b ∘ a) ∘ x) ((b ∘ a) ∘ y))
  : RelationSpanPreservationMap r s p q (b ∘ a) U
      ≈ RelationSpanPreservationMap u v p q b W
        ∘ RelationSpanPreservationMap r s u v a V.
Proof.
  apply (relation_span_preservation_unique r s p q (b ∘ a) U J);
    eapply relation_span_comp_boundary;
    [apply relation_span_preservation_left | apply relation_span_preservation_left
    | apply relation_span_preservation_right | apply relation_span_preservation_right].
Qed.
