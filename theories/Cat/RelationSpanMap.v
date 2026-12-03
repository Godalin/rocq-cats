From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Product.Core
  Cat.RelationSpan.

(** * Maps of Actual Relation Spans

    A base arrow and a relation-object arrow with two commuting leg squares
    transport generalized relation witnesses. No products or equivalence
    assumptions are needed for this input layer. *)

(** * 实际关系跨度的映射

    基底箭头、关系对象箭头及两个交换边方形运输广义关系见证。
    此输入层不要求积或等价关系假设。 *)

Definition relation_span_map {C : Cat} {R A S B : C}
    (r s : Hom R A) (u v : Hom S B) (a : Hom A B) (j : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
    {Q : C} {x y : Hom Q A} (M : relation_span r s x y)
  : relation_span u v (a ∘ x) (a ∘ y).
Proof.
  exists (j ∘ M.1). destruct M as [k [K1 K2]].
  change ((u ∘ (j ∘ k) ≈ a ∘ x) ∧ (v ∘ (j ∘ k) ≈ a ∘ y)).
  split; rewrite <- comp_assoc; [rewrite F | rewrite G];
    rewrite comp_assoc; [rewrite K1 | rewrite K2]; reflexivity.
Defined.

(** The identity leg square uses only the category unit laws. *)

(** 恒等边方形只使用范畴单位律。 *)

Lemma relation_span_id_boundary {C : Cat} {R A : C} (r : Hom R A)
  : r ∘ id[R] ≈ id[A] ∘ r.
Proof. rewrite comp_id_l, comp_id_r. reflexivity. Qed.

(** Composite leg squares are derived rather than supplied as extra fields. *)

(** 复合边方形由原方形导出，不要求附加字段。 *)

Lemma relation_span_comp_boundary {C : Cat} {R A S B T D : C}
    (r : Hom R A) (u : Hom S B) (p : Hom T D)
    (a : Hom A B) (b : Hom B D) (j : Hom R S) (k : Hom S T)
    (F : u ∘ j ≈ a ∘ r) (G : p ∘ k ≈ b ∘ u)
  : p ∘ (k ∘ j) ≈ (b ∘ a) ∘ r.
Proof. rewrite <- comp_assoc, G, comp_assoc, F, <- comp_assoc. reflexivity. Qed.

(** ** Laws on the Retained Factors

    Compare actual factor arrows by Hom equality, never equality of the
    dependent relation-witness records. *)

(** ** 保留因子的定律

    用 Hom 相等比较实际因子箭头，不比较依赖关系见证记录的相等。 *)

Section RelationSpanMapLaws.
Context {C : Cat} {R A S B : C} (r s : Hom R A) (u v : Hom S B)
  (a : Hom A B) (j : Hom R S) (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s).

(** Equal relation maps and equal input factors give equal output factors. *)

(** 相等的关系映射与输入因子给出相等输出因子。 *)

Theorem relation_span_map_factor_congr (a' : Hom A B) (j' : Hom R S)
    (F' : u ∘ j' ≈ a' ∘ r) (G' : v ∘ j' ≈ a' ∘ s)
    {Q : C} {x y x' y' : Hom Q A}
    (M : relation_span r s x y) (N : relation_span r s x' y')
    (J : j ≈ j') (K : M.1 ≈ N.1)
  : (relation_span_map r s u v a j F G M).1
      ≈ (relation_span_map r s u v a' j' F' G' N).1.
Proof. exact (comp_proper j j' J M.1 N.1 K). Qed.

(** Precomposition commutes with mapping factors by the original associator. *)

(** 预合成与因子映射通过原结合律交换。 *)

Theorem relation_span_map_subst {Q D : C} {x y : Hom Q A}
    (M : relation_span r s x y) (b : Hom D Q)
  : (relation_span_subst u v (relation_span_map r s u v a j F G M) b).1
      ≈ (relation_span_map r s u v a j F G (relation_span_subst r s M b)).1.
Proof. exact (comp_assoc j M.1 b). Qed.

(** Composition retains the composite relation-object map. *)

(** 复合保留关系对象映射的复合。 *)

Theorem relation_span_map_comp {T D : C} (p q : Hom T D)
    (b : Hom B D) (k : Hom S T) (H : p ∘ k ≈ b ∘ u) (I : q ∘ k ≈ b ∘ v)
    {Q : C} {x y : Hom Q A} (M : relation_span r s x y)
  : (relation_span_map u v p q b k H I (relation_span_map r s u v a j F G M)).1
      ≈ (relation_span_map r s p q (b ∘ a) (k ∘ j)
          (relation_span_comp_boundary r u p a b j k F H)
          (relation_span_comp_boundary s v q a b j k G I) M).1.
Proof. symmetry. exact (comp_assoc k j M.1). Qed.

End RelationSpanMapLaws.

(** Identity mapping keeps the original factor up to the specified unit law. *)

(** 恒等映射按指定单位律保留原因子。 *)

Theorem relation_span_map_id {C : Cat} {R A Q : C} (r s : Hom R A)
    {x y : Hom Q A} (M : relation_span r s x y)
  : (relation_span_map r s r s id[A] id[R]
      (relation_span_id_boundary r) (relation_span_id_boundary s) M).1 ≈ M.1.
Proof. exact (comp_id_l M.1). Qed.

(** Target joint monicity derives uniqueness of the relation-object arrow
    from equality of base arrows; no witness-record equality is required. *)

(** 目标联合单态性从基底箭头相等导出关系对象箭头唯一性，不要求见证记录相等。 *)

Theorem relation_span_map_unique {C : Cat} {R A S B : C}
    (r s : Hom R A) (u v : Hom S B) (J : is_jointly_monic u v)
    (a a' : Hom A B) (j j' : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
    (F' : u ∘ j' ≈ a' ∘ r) (G' : v ∘ j' ≈ a' ∘ s) (K : a ≈ a')
  : j ≈ j'.
Proof. apply J; [rewrite F, F', K | rewrite G, G', K]; reflexivity. Qed.

(** ** Displayed Relation Preservation

    Only this bridge uses products. It keeps the supplied relation arrow
    as the factor between the same-R/S Sub displays. *)

(** ** 展示后的关系保持

    只有此桥接使用积，并将给定关系箭头保留为原 R/S 子对象展示之间的因子。 *)

Definition relation_span_sub_map {C : Cat} `{HP : !HasProduct C} {R A S B : C}
    (r s : Hom R A) (u v : Hom S B) (JR : is_jointly_monic r s)
    (JS : is_jointly_monic u v) (a : Hom A B) (j : Hom R S)
    (F : u ∘ j ≈ a ∘ r) (G : v ∘ j ≈ a ∘ s)
  : is_factored_through (RelationSpanSub u v JS) ((a × a) ∘ RelationSpanSub r s JR).
Proof.
  exists j. change ((a × a) ∘ ⟨r,s⟩ ≈ ⟨u,v⟩ ∘ j).
  rewrite cross_η, !product_comp_r, !comp_assoc, product_β1, product_β2, F, G.
  reflexivity.
Defined.
