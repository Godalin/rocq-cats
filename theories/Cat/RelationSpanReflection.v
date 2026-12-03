From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Product.Core
  Cat.RelationSpan
  Cat.RelationSpanMap.

(** * Reflection of Raw Relation Spans

    Use actual factors and specified Hom equality. Products, equivalence
    laws and quotient choices are not needed for this layer. *)

(** * 原始关系跨度的反映

    使用实际因子及指定 Hom 相等；本层不要求积、等价律或商选择。 *)

(** Joint monicity compares the factors, not their witness records. *)

(** 联合单态性比较因子，不比较其见证记录。 *)

Theorem relation_span_factor_unique {C : Cat} {R A Q : C}
    (r s : Hom R A) (J : is_jointly_monic r s) {x y : Hom Q A}
    (M N : relation_span r s x y) : M.1 ≈ N.1.
Proof.
  apply J.
  - transitivity x; [exact (fst M.2) | symmetry; exact (fst N.2)].
  - transitivity y; [exact (snd M.2) | symmetry; exact (snd N.2)].
Qed.

(** A left inverse transports mapped endpoints back to their originals. *)

(** 左逆将映射后的端点运输回原端点。 *)

Lemma relation_span_linv_boundary {C : Cat} {A B Q : C}
    (a : Hom A B) (b : Hom B A) (L : b ∘ a ≈ id[A]) (x : Hom Q A)
  : b ∘ (a ∘ x) ≈ x.
Proof. rewrite <- comp_assoc, L, comp_id_l. reflexivity. Qed.

(** A reverse span map over a left inverse reflects relations. Retain
    its composite with the supplied factor; no right inverse is required. *)

(** 左逆之上的反向跨度映射反映关系。保留其与给定因子的复合，不要求右逆。 *)

Definition relation_span_reflect_linv {C : Cat} {R A S B : C}
    (r s : Hom R A) (u v : Hom S B) (a : Hom A B) (b : Hom B A)
    (k : Hom S R) (L : b ∘ a ≈ id[A])
    (F : r ∘ k ≈ b ∘ u) (G : s ∘ k ≈ b ∘ v)
    {Q : C} {x y : Hom Q A} (M : relation_span u v (a ∘ x) (a ∘ y))
  : relation_span r s x y
  := relation_span_congr r s (relation_span_linv_boundary a b L x)
       (relation_span_linv_boundary a b L y)
       (relation_span_map u v r s b k F G M).

(** ** Reflection through a Given Pair Display

    Only this conversion needs products. Reuse the two factor conversions
    around the caller's reflection operation, retaining its actual result. *)

(** ** 经给定配对展示的反映

    只有此转换需要积。在调用者反映运算两侧复用两个因子转换，保留其实际结果。 *)

Definition relation_span_pair_reflection {C : Cat} `{HP : !HasProduct C}
    {R A S B : C} (r s : Hom R A) (u v : Hom S B) (a : Hom A B)
    (V : ∀ Q (x y : Hom Q A),
      relation_span u v (a ∘ x) (a ∘ y) → relation_span r s x y)
    {Q : C} (x y : Hom Q A)
    (M : is_factored_through ⟨u,v⟩ ⟨a ∘ x,a ∘ y⟩)
  : is_factored_through ⟨r,s⟩ ⟨x,y⟩
  := relation_span_pair_factor r s (V Q x y (pair_factor_relation_span u v M)).
