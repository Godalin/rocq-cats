From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Coequalizer
  Topos.Sub
  Topos.Representation
  Topos.Conjunction
  Topos.Image
  Topos.EffectiveEpi.

Import Cats.Cat.Exponential.Core.

(** * Effective Equivalence Subobjects

    Fix named terminal, classifier, pullback, product and relative exponential
    choices. A supplied subobject of [A × A] is an equivalence relation when
    its Type-valued factor relation is an equivalence at every test object.
    Curry its characteristic predicate and use the existing chosen image. *)

(** * 有效的等价子对象

    固定具名终对象、分类子、拉回、积及相对指数选择。若给定 [A × A] 子对象的
    Type 值分解关系在每个测试对象上均为等价关系，则将其特征谓词柯里化，
    再使用已有选定像。 *)

Section EquivalenceClasses.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A : C} (R : Sub (A × A))
  (ER : ∀ Q : C, Equivalence
    (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩)).

(** The class map records the characteristic predicate with its first
    coordinate fixed. No set of quotient representatives is chosen. *)

(** 类映射记录固定第一坐标后的特征谓词，不选择商代表元集合。 *)

Definition RelationClassMap : Hom A (Ω ^ A) := ƛ (χ (sub_mono _ R)).

(** Evaluation is the original currying substitution law. *)

(** 求值就是原柯里化代入定律。 *)

Local Theorem relation_class_app {Q : C} (x y : Hom Q A)
  : app (RelationClassMap ∘ x) y ≈ χ (sub_mono _ R) ∘ ⟨x, y⟩.
Proof.
  unfold RelationClassMap. rewrite <- exp_curry_comp_r, exp_app_β.
  rewrite ?comp_assoc, ?cross_η, ?product_comp_r, ?comp_assoc,
    ?product_β1, ?product_β2, ?comp_id_l, ?comp_id_r. reflexivity.
Qed.

(** A supplied factor is transported by actual precomposition. *)

(** 给定分解因子通过实际预合成传递。 *)

Local Definition relation_subst {Q D : C} {x y : Hom Q A}
    (F : is_factored_through R ⟨x, y⟩) (a : Hom D Q)
  : is_factored_through R ⟨x ∘ a, y ∘ a⟩.
Proof.
  destruct F as [k F]. exists (k ∘ a).
  rewrite <- product_comp_r, F, comp_assoc. reflexivity.
Defined.

(** Truth tests determine a predicate by the existing classifier uniqueness
    theorem, without equality of functions or proof fields. *)

(** 由既有分类子唯一性定理，真值测试确定谓词，无需函数或证明域相等。 *)

Local Theorem predicate_truth_ext {X : C} (f g : Hom X Ω)
    (F : ∀ Q (a : Hom Q X),
      f ∘ a ≈ truth ∘ ! ↔ g ∘ a ≈ truth ∘ !)
  : f ≈ g.
Proof.
  transitivity (χ (sub_mono _ (ClassifiedSub g))).
  - apply classifier_char_by_factors. intros Q a. split.
    + intros Hf. apply (fst (classifier_char_factor
        (sub_mono _ (ClassifiedSub g)) a)).
      rewrite classified_sub_char. exact (fst (F Q a) Hf).
    + intros Hf. pose (Hg := snd (classifier_char_factor
        (sub_mono _ (ClassifiedSub g)) a) Hf).
      rewrite classified_sub_char in Hg. exact (snd (F Q a) Hg).
  - apply classified_sub_char.
Qed.

(** Equal class predicates retain a factor into the original relation
    object. Reflexivity identifies the diagonal truth test. *)

(** 相等类谓词保留进入原关系对象的因子；自反性识别对角真值测试。 *)

Definition relation_class_member {Q : C} (x y : Hom Q A)
    (F : RelationClassMap ∘ x ≈ RelationClassMap ∘ y)
  : is_factored_through R ⟨x, y⟩.
Proof.
  apply (fst (classifier_char_factor (sub_mono _ R) ⟨x, y⟩)).
  transitivity (app (RelationClassMap ∘ x) y).
  - symmetry. apply relation_class_app.
  - rewrite F, relation_class_app.
    destruct (ER Q) as [Hr Hs Ht].
    exact (snd (classifier_char_factor (sub_mono _ R) ⟨y, y⟩) (Hr y)).
Defined.

(** Transporting the parameterized characteristic predicate gives its
    explicit generalized-element test. *)

(** 传递带参数特征谓词，给出其显式广义元素测试。 *)

Local Theorem relation_parameter_test {Q D : C} (x : Hom Q A)
    (a : Hom D (Q × A))
  : (χ (sub_mono _ R) ∘ (x × id[A])) ∘ a
    ≈ χ (sub_mono _ R) ∘ ⟨x ∘ (π1 ∘ a), π2 ∘ a⟩.
Proof.
  rewrite comp_assoc, cross_η, product_comp_r, !comp_assoc, comp_id_l.
  reflexivity.
Qed.

(** Symmetry and transitivity make related generalized elements have equal
    class predicates, with classifier equality rather than function equality. *)

(** 对称性和传递性使相关广义元素具有相等类谓词；使用分类子相等而非函数相等。 *)

Theorem relation_member_class {Q : C} (x y : Hom Q A)
    (F : is_factored_through R ⟨x, y⟩)
  : RelationClassMap ∘ x ≈ RelationClassMap ∘ y.
Proof.
  apply exp_ext. unfold RelationClassMap.
  rewrite !exp_uncurry_comp_r, !exp_β.
  apply predicate_truth_ext. intros D a.
  pose (K := relation_subst F (π1 ∘ a)).
  destruct (ER D) as [Hr Hs Ht]. split.
  - intros Hx. rewrite relation_parameter_test in Hx.
    rewrite relation_parameter_test.
    apply (snd (classifier_char_factor (sub_mono _ R)
      ⟨y ∘ (π1 ∘ a), π2 ∘ a⟩)).
    exact (Ht _ _ _ (Hs _ _ K)
      (fst (classifier_char_factor (sub_mono _ R)
        ⟨x ∘ (π1 ∘ a), π2 ∘ a⟩) Hx)).
  - intros Hy.
    rewrite relation_parameter_test in Hy.
    rewrite relation_parameter_test.
    apply (snd (classifier_char_factor (sub_mono _ R)
      ⟨x ∘ (π1 ∘ a), π2 ∘ a⟩)).
    exact (Ht _ _ _ K (fst (classifier_char_factor (sub_mono _ R)
      ⟨y ∘ (π1 ∘ a), π2 ∘ a⟩) Hy)).
Qed.

End EquivalenceClasses.

(** The class map respects equivalent subobject presentations by classifier
    uniqueness and the existing respectful currying operation. *)

(** 由分类子唯一性及已有柯里化保相等性，类映射尊重等价子对象表示。 *)

Global Instance relation_class_map_proper {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
    `{HX : !HasExponential HP} {A : C}
  : Proper (Sub_eq (A × A) ==> ≈[A, Ω ^ A]) RelationClassMap.
Proof.
  intros R S F. unfold RelationClassMap. apply exp_curry_proper.
  exact (classifier_char_subobject_proper R S F).
Qed.

(** ** The Existing Image as Quotient

    Retain the same named choices and equivalence subobject. The class-map
    image supplies the quotient object and epi. Class equality identifies
    its kernel with the original relation object, not an ambient pullback. *)

(** ** 以已有像作为商

    保留相同具名选择及等价子对象。类映射的像给出商对象及满态射。类相等将
    其核识别为原关系对象，而非环境拉回。 *)

Section EquivalenceQuotient.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A : C} (R : Sub (A × A))
  (ER : ∀ Q : C, Equivalence
    (λ x y : Hom Q A, is_factored_through R ⟨x, y⟩)).

(** The quotient is the existing selected image of the class map. *)

(** 商就是类映射的已有选定像。 *)

Definition EquivalenceQuotient : C := ToposImage (RelationClassMap R).

(** Keep the same chosen image factor as quotient projection. *)

(** 保留同一选定像分解因子作为商投影。 *)

Definition equivalence_quotient : Hom A EquivalenceQuotient
  := topos_image_factor (RelationClassMap R).

(** The existing general image theorem supplies epimorphicity. *)

(** 已有一般像定理给出满性。 *)

Theorem equivalence_quotient_epi : is_epi equivalence_quotient.
Proof. exact (topos_image_factor_epi (RelationClassMap R)). Qed.

(** Equality after the quotient is equivalent to an actual factor into R.
    The reverse implication retains the classifier-selected relation factor. *)

(** 商后相等当且仅当存在进入 R 的实际因子；反向保留分类子选定的关系因子。 *)

Definition equivalence_quotient_relation {Q : C} (x y : Hom Q A)
  : is_factored_through R ⟨x, y⟩
    ↔ equivalence_quotient ∘ x ≈ equivalence_quotient ∘ y.
Proof.
  pose (I := @topos_image_factor_comm C HT HC PB HP HX A (Ω ^ A)
    (RelationClassMap R)). split.
  - intros F.
    apply (@mor_mono C EquivalenceQuotient (Ω ^ A)
      (sub_mono _ (ToposImage (RelationClassMap R))) Q).
    unfold equivalence_quotient. rewrite <- !comp_assoc.
    transitivity (RelationClassMap R ∘ x); [exact (comp_r x I) |].
    transitivity (RelationClassMap R ∘ y).
    + exact (relation_member_class R ER x y F).
    + symmetry. exact (comp_r y I).
  - intros F. apply (relation_class_member R ER x y).
    pose (J := comp_l (ToposImage (RelationClassMap R)) F).
    unfold equivalence_quotient in J. rewrite <- !comp_assoc in J.
    transitivity ((ToposImage (RelationClassMap R) ∘
      topos_image_factor (RelationClassMap R)) ∘ x).
    + symmetry. exact (comp_r x I).
    + transitivity ((ToposImage (RelationClassMap R) ∘
        topos_image_factor (RelationClassMap R)) ∘ y).
      * exact J.
      * exact (comp_r y I).
Defined.

(** The original relation object and its original projections are a kernel
    pair of the selected quotient, retaining actual relation factors. *)

(** 原关系对象及其原投影是选定商的核对，并保留实际关系因子。 *)

Definition equivalence_relation_kernel
  : is_pullback equivalence_quotient equivalence_quotient R (π1 ∘ R) (π2 ∘ R).
Proof.
  split.
  - apply (fst (equivalence_quotient_relation (π1 ∘ R) (π2 ∘ R))).
    exists id[R]. rewrite comp_id_r. symmetry. apply product_η.
  - intros Q x y F.
    destruct (snd (equivalence_quotient_relation x y) F) as [k Hk].
    exists k. split.
    + split.
      * rewrite comp_assoc, <- Hk, product_β1. reflexivity.
      * rewrite comp_assoc, <- Hk, product_β2. reflexivity.
    + intros z [Hz1 Hz2].
      apply (@mor_mono C R (A × A) (sub_mono _ R) Q).
      transitivity ⟨x, y⟩.
      * apply (product_pair_unique Q x y).
        split; rewrite <- comp_assoc; assumption.
      * exact Hk.
Defined.

(** Reuse effective-epi descent to expose the full quotient universal
    property. No second coequalizer construction is selected. *)

(** 复用有效满态下降给出完整商泛性质，不选择第二个余等化子构造。 *)

Definition equivalence_quotient_universal
  : is_coequalizer (π1 ∘ R) (π2 ∘ R) EquivalenceQuotient equivalence_quotient
  := epi_kernel_pair_coequalizer equivalence_relation_kernel equivalence_quotient_epi.

End EquivalenceQuotient.
