From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Preorder
  Cat.Natural
  Cat.Adjunction
  Cat.Logic.Adjunction
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Equalizer
  Cat.EqualizerMorphism
  Cat.Pullback
  Cat.Morphism
  Cat.SubobjectIntersection
  Cat.Limit.Finite
  Topos.Sub
  Topos.Representation
  Topos.Conjunction
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.Implication
  Topos.Forall.

(** * Universal Quantification Along Arbitrary Arrows

    Classify the equalizer expressing an arrow's graph in a product.
    Quantify the implication from that graph to the supplied predicate
    using the existing projection quantifier. Restriction and the Heyting
    adjunction give the right adjunction to arbitrary substitution. *)

(** * 沿任意箭头的全称量化

    分类积中表示箭头图关系的等化子。使用既有投影量词，量化从图关系到给定
    谓词的蕴含。限制与 Heyting 伴随给出任意代入的右伴随。 *)

(** ** Graph Predicates and Restriction

    Fix named terminal, classifier, products, pullbacks and equalizers.
    The general equalizer already supplies the graph inclusion and its
    mediators; no second universal property is constructed here. *)

(** ** 图谓词与限制

    固定具名终对象、分类子、积、拉回及等化子。一般等化子已提供图包含及其
    中介，此处不再构造第二套泛性质。 *)

Section GraphPredicates.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
  `{PB : !HasPullback C} `{EQ : !HasEqualizer C}.

(** The graph holds exactly where the first coordinate equals the
    image of the second coordinate under the supplied arrow. *)

(** 当第一坐标等于第二坐标在给定箭头下的像时，图关系成立。 *)

Definition graph_predicate {X Y : C} (k : Hom X Y)
  : Hom (Y × X) Ω
  := χ (EqualizerMono
      (equalizer_universal (f := (π1 : Hom (Y × X) Y)) (g := k ∘ π2))).

(** Graph truth is precisely the existing equalizer factor criterion,
    composed with the classifier's factor criterion. *)

(** 图关系为真恰好由已有等化子分解判据与分类子分解判据的复合刻画。 *)

Definition graph_predicate_true {X Y Q : C} (k : Hom X Y)
    (a : Hom Q (Y × X))
  : graph_predicate k ∘ a ≈ truth ∘ !
    ↔ π1 ∘ a ≈ (k ∘ π2) ∘ a.
Proof.
  pose (E := equalizer_universal
    (f := (π1 : Hom (Y × X) Y)) (g := k ∘ π2)).
  pose (F := classifier_char_factor (EqualizerMono E) a).
  pose (U := equalizer_factor E a). split.
  - intros H. exact (fst U (fst F H)).
  - intros H. exact (snd F (snd U H)).
Defined.

(** Equal base arrows have equal graph predicates even when their chosen
    equalizer objects differ. *)

(** 即使选定等化子对象不同，相等基底箭头仍有相等图谓词。 *)

Global Instance graph_predicate_proper {X Y : C}
  : Proper (≈[X, Y] ==> ≈[Y × X, Ω]) graph_predicate.
Proof.
  intros k k' Hk.
  apply (classifier_char_by_factors (EqualizerMono
    (equalizer_universal (f := (π1 : Hom (Y × X) Y)) (g := k' ∘ π2)))).
  intros Q a.
  pose (G := graph_predicate_true k a).
  pose (E := equalizer_factor
    (equalizer_universal (f := (π1 : Hom (Y × X) Y)) (g := k' ∘ π2)) a).
  split.
  - intros H. apply (snd E). rewrite <- Hk. exact (fst G H).
  - intros H. apply (snd G). rewrite Hk. exact (fst E H).
Qed.

(** Restrict a product-context entailment to the graph. The forward
    map substitutes the retained equalizer factor of the graph pairing;
    the reverse map substitutes its second projection. *)

(** 将积上下文蕴含限制到图关系。正向映射代入图配对所保留的等化子因子，
    反向映射代入其第二投影。 *)

Definition predicate_graph_restriction {X Y : C} (k : Hom X Y)
    (r : Hom Y Ω) (f : Hom X Ω)
  : (r ∘ π1) ∧Ω graph_predicate k ⊢Ω f ∘ π2 ↔ r ∘ k ⊢Ω f.
Proof.
  pose (E := equalizer_universal
    (f := (π1 : Hom (Y × X) Y)) (g := k ∘ π2)).
  pose (U := predicate_le_mono_restriction (EqualizerMono E)
    (r ∘ π1) (f ∘ π2)).
  assert (Hgraph : (π1 : Hom (Y × X) Y) ∘ ⟨k, id[X]⟩
    ≈ (k ∘ π2) ∘ ⟨k, id[X]⟩).
  { rewrite comp_assoc, product_β1, product_β2, comp_id_r. reflexivity. }
  split.
  - intros H.
    assert (L : ((r ∘ π1) ∘ ιeq[π1, k ∘ π2]) ∘ eq⟨⟨k, id[X]⟩, Hgraph⟩
      ⊢Ω ((f ∘ π2) ∘ ιeq[π1, k ∘ π2]) ∘ eq⟨⟨k, id[X]⟩, Hgraph⟩).
    { exact (predicate_le_subst eq⟨⟨k, id[X]⟩, Hgraph⟩ (fst U H)). }
    assert (Er : ((r ∘ π1) ∘ ιeq[π1, k ∘ π2]) ∘ eq⟨⟨k, id[X]⟩, Hgraph⟩
      ≈ r ∘ k).
    { rewrite !comp_assoc, equalizer_β, product_β1. reflexivity. }
    assert (Ef : ((f ∘ π2) ∘ ιeq[π1, k ∘ π2]) ∘ eq⟨⟨k, id[X]⟩, Hgraph⟩
      ≈ f).
    { rewrite !comp_assoc, equalizer_β, product_β2, comp_id_r. reflexivity. }
    exact (fst (predicate_le_proper _ _ Er _ _ Ef) L).
  - intros H. apply (snd U).
    assert (L : (r ∘ k) ∘ (π2 ∘ ιeq[π1, k ∘ π2])
      ⊢Ω f ∘ (π2 ∘ ιeq[π1, k ∘ π2])).
    { exact (predicate_le_subst (π2 ∘ ιeq[π1, k ∘ π2]) H). }
    assert (Er : (r ∘ k) ∘ (π2 ∘ ιeq[π1, k ∘ π2])
      ≈ (r ∘ π1) ∘ ιeq[π1, k ∘ π2]).
    { rewrite !comp_assoc, <- (comp_assoc k π2 _), <- equalizer_comm.
      reflexivity. }
    assert (Ef : f ∘ (π2 ∘ ιeq[π1, k ∘ π2])
      ≈ (f ∘ π2) ∘ ιeq[π1, k ∘ π2]).
    { symmetry. apply comp_assoc. }
    exact (fst (predicate_le_proper _ _ Er _ _ Ef) L).
Defined.

End GraphPredicates.

(** ** Arbitrary Substitution and Its Right Adjoint

    Fix terminal, classifier, pullback, product and relative exponential
    choices. Derive equalizers once from these same products and pullbacks
    for both graph predicates and implication. No independent equalizer
    choice or further topos axiom is required. *)

(** ** 任意代入及其右伴随

    固定终对象、分类子、拉回、积及相对指数选择。从同一积和拉回导出一套
    等化子，供图谓词与蕴含共同使用。不要求独立等化子选择或额外拓扑斯公理。 *)

(** Quantify all potential source values, guarded by the arrow's graph.
    The bound object of the existing projection quantifier is [X]. *)

(** 以箭头图关系为条件，量化所有可能的源值；既有投影量词的约束对象为 [X]。 *)

Definition forall_along {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
    `{HP : !HasProduct C} `{HE : !HasExponential HP}
    {X Y : C} (k : Hom X Y) (f : Hom X Ω)
  : Hom Y Ω
  := let EQ := @ProductPullbackEqualizer C HP PB in
      ∀Ω[X] (@implication C HT HC HP EQ (Y × X)
        (@graph_predicate C HT HC HP EQ X Y k) (f ∘ π2)).

Notation "'∀Ω⟦' k ';' f '⟧'" := (forall_along k f)
  (at level 0)
  : hom_scope.

(** Work with these same named choices throughout the correspondence and
    its induced functor. The derived equalizer is shared by graph and implication. *)

(** 在对应及其诱导函子中始终使用同一组具名选择；图关系与蕴含共享导出的等化子。 *)

Section UniversalQuantification.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HE : !HasExponential HP}.
Let EQ : HasEqualizer C := @ProductPullbackEqualizer C HP PB.
Local Existing Instance EQ.

(** Combine projection quantification, implication and graph restriction.
    Both transposes retain the original Type-valued factors. *)

(** 组合投影量化、蕴含及图限制；两个转置均保留原有 Type 值因子。 *)

Definition predicate_forall_along_universal {X Y : C} (k : Hom X Y)
    (r : Hom Y Ω) (f : Hom X Ω)
  : r ∘ k ⊢Ω f ↔ r ⊢Ω ∀Ω⟦k; f⟧.
Proof.
  pose (G := predicate_graph_restriction k r f).
  pose (I := predicate_implication_universal
    (r ∘ π1) (graph_predicate k) (f ∘ π2)).
  pose (F := predicate_forall_universal X r
    (graph_predicate k ⇒Ω (f ∘ π2))). split.
  - intros H. exact (fst F (fst I (snd G H))).
  - intros H. exact (fst G (snd I (snd F H))).
Defined.

(** Evaluation is the reverse transpose of quantified reflexivity. *)

(** 求值是量化后自反性的反向转置。 *)

Definition predicate_forall_along_eval {X Y : C} (k : Hom X Y) (f : Hom X Ω)
  : (∀Ω⟦k; f⟧) ∘ k ⊢Ω f
  := snd (predicate_forall_along_universal k (∀Ω⟦k; f⟧) f)
      (predicate_le_refl (∀Ω⟦k; f⟧)).

(** Introduction quantifies the substitution of a predicate on the target. *)

(** 引入对目标谓词的代入作全称量化。 *)

Definition predicate_forall_along_intro {X Y : C} (k : Hom X Y) (r : Hom Y Ω)
  : r ⊢Ω ∀Ω⟦k; r ∘ k⟧
  := fst (predicate_forall_along_universal k r (r ∘ k))
      (predicate_le_refl (r ∘ k)).

(** Monotonicity follows from evaluation and the same right adjunction. *)

(** 单调性由求值及同一右伴随导出。 *)

Definition predicate_forall_along_mono {X Y : C} (k : Hom X Y)
    {f g : Hom X Ω} (H : f ⊢Ω g)
  : ∀Ω⟦k; f⟧ ⊢Ω ∀Ω⟦k; g⟧
  := fst (predicate_forall_along_universal k (∀Ω⟦k; f⟧) g)
      (predicate_le_trans (predicate_forall_along_eval k f) H).

(** On a product projection, the arbitrary-arrow construction agrees
    with the original quantifier in specified predicate equality. The
    selected graph objects and factor records need not be equal. *)

(** 在积投影上，任意箭头构造与原量词按指定谓词相等一致，
    不要求选定图对象及因子记录相等。 *)

Theorem forall_along_projection (A X : C) (f : Hom (X × A) Ω)
  : ∀Ω⟦(π1 : Hom (X × A) X); f⟧ ≈ ∀Ω[A] f.
Proof.
  apply (fst (predicate_le_eq _ _)). split.
  - apply (fst (predicate_forall_universal A _ f)).
    apply predicate_forall_along_eval.
  - apply (fst (predicate_forall_along_universal π1 _ f)).
    apply predicate_forall_eval.
Qed.

(** Respectfulness in the arrow and predicate is derived from the
    adjunction, without equality of selected graph objects. *)

(** 对箭头与谓词的保相等性由伴随导出，不要求选定图对象相等。 *)

Global Instance forall_along_proper {X Y : C}
  : Proper (≈[X, Y] ==> ≈[X, Ω] ==> ≈[Y, Ω]) forall_along.
Proof.
  intros k k' Hk f f' Hf. apply (fst (predicate_le_eq _ _)). split.
  - apply (fst (predicate_forall_along_universal k' (∀Ω⟦k; f⟧) f')).
    rewrite <- Hk.
    exact (predicate_le_trans (predicate_forall_along_eval k f)
      (fst (classified_sub_congr Hf))).
  - apply (fst (predicate_forall_along_universal k (∀Ω⟦k'; f'⟧) f)).
    rewrite Hk.
    exact (predicate_le_trans (predicate_forall_along_eval k' f')
      (snd (classified_sub_congr Hf))).
Qed.

(** The right-adjoint predicate functor retains these monotonicity maps. *)

(** 右伴随谓词函子保留这些单调性映射。 *)

Definition PredicateForallAlongF {X Y : C} (k : Hom X Y)
  : Fct (PredicateCat X) (PredicateCat Y)
  := @PreorderF _ _ _ _ (PredicatePreorder X) (PredicatePreorder Y)
      (forall_along k) (λ f g H, predicate_forall_along_mono k H).

(** Assemble the actual right adjunction with the generic preorder bridge. *)

(** 用一般预序桥梁组装实际右伴随。 *)

Definition PredicateForallAlongAdj {X Y : C} (k : Hom X Y)
  : PredicateReindexF k ⊣ PredicateForallAlongF k
  := PreorderAdj (PredicateReindexF k) (PredicateForallAlongF k)
      (predicate_forall_along_universal k).

(** Forward transposition preserves the composite correspondence map. *)

(** 正向转置保留复合对应映射。 *)

Definition predicate_forall_along_adjunct_data {X Y : C} (k : Hom X Y)
    (r : Hom Y Ω) (f : Hom X Ω) (H : r ∘ k ⊢Ω f)
  : adjunct (PredicateForallAlongAdj k) H
    = fst (predicate_forall_along_universal k r f) H
  := eq_refl.

(** Reverse transposition preserves the composite restriction map. *)

(** 反向转置保留复合限制映射。 *)

Definition predicate_forall_along_unadjunct_data {X Y : C} (k : Hom X Y)
    (r : Hom Y Ω) (f : Hom X Ω) (H : r ⊢Ω ∀Ω⟦k; f⟧)
  : unadjunct (PredicateForallAlongAdj k) H
    = snd (predicate_forall_along_universal k r f) H
  := eq_refl.

(** The actual unit is the retained introduction factor. *)

(** 实际单位就是保留的引入因子。 *)

Definition predicate_forall_along_unit_data {X Y : C} (k : Hom X Y)
    (r : Hom Y Ω)
  : adj_unit (PredicateForallAlongAdj k) r = predicate_forall_along_intro k r
  := eq_refl.

(** The actual counit is the retained evaluation factor. *)

(** 实际余单位就是保留的求值因子。 *)

Definition predicate_forall_along_counit_data {X Y : C} (k : Hom X Y)
    (f : Hom X Ω)
  : adj_counit (PredicateForallAlongAdj k) f = predicate_forall_along_eval k f
  := eq_refl.

End UniversalQuantification.
