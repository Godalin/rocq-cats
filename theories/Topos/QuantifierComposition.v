From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Adjunction
  Cat.Logic.Natural
  Cat.Terminal
  Cat.Pullback
  Cat.Product.Core
  Cat.Exponential.Core
  Topos.Sub
  Topos.Representation
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.PredicateReindex
  Topos.ForallAlong
  Topos.Exists.

(** * Coherent Quantifier Composition

    The generic composition of the existing adjunctions supplies the
    comparison maps. Reindexing boundaries relate the composite adjoint
    to quantification along the composite arrow; no universal property
    or selected image/graph object is rebuilt. *)

(** * 相干的量词复合

    既有伴随的一般复合提供比较映射。重索引边界将复合伴随与沿复合箭头的
    量化联系起来，不重建泛性质或选定像／图对象。 *)

(** ** Identity and Composition Comparisons

    Fix the same terminal, classifier, pullback, product and relative
    exponential choices used by both quantifiers. Comparison factors
    are transparent transposes through the existing adjunctions. *)

(** ** 恒等与复合比较

    固定两种量词使用的同一终对象、分类子、拉回、积及相对指数选择。
    比较因子是通过既有伴随得到的透明转置。 *)

Section QuantifierComposition.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** Universal quantification along an identity is equivalent to the
    original predicate, retaining the counit and introduction transposes. *)

(** 沿恒等的全称量化等价于原谓词，保留余单位与引入转置。 *)

Definition predicate_forall_along_id {X : C} (p : Hom X Ω)
  : (∀Ω⟦id[X]; p⟧ ⊢Ω p) ∧ (p ⊢Ω ∀Ω⟦id[X]; p⟧).
Proof.
  pose (A := PredicateForallAlongAdj id[X]). split.
  - exact (adj_counit A p ∘ InvN (PredicateReindexIdIso X).1
      (PredicateReindexIdIso X).2 (∀Ω⟦id[X]; p⟧)).
  - exact (adjunct A ((PredicateReindexIdIso X).1 p)).
Defined.

(** The existential identity comparison retains its left-adjoint maps. *)

(** 存在恒等比较保留其左伴随映射。 *)

Definition predicate_exists_id {X : C} (p : Hom X Ω)
  : (∃Ω[id[X]] p ⊢Ω p) ∧ (p ⊢Ω ∃Ω[id[X]] p).
Proof.
  pose (A := PredicateExistsAdj id[X]). split.
  - exact (unadjunct A (InvN (PredicateReindexIdIso X).1
      (PredicateReindexIdIso X).2 p)).
  - exact ((PredicateReindexIdIso X).1 (∃Ω[id[X]] p) ∘ adj_unit A p).
Defined.

(** Compare iterated right adjoints with the right adjoint along the
    composite, using the counits of the generic composite adjunction. *)

(** 用一般复合伴随的余单位，将迭代右伴随与沿复合箭头的右伴随比较。 *)

Definition predicate_forall_along_comp {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z) (p : Hom X Ω)
  : (∀Ω⟦l; ∀Ω⟦k; p⟧⟧ ⊢Ω ∀Ω⟦l ∘ k; p⟧)
    ∧ (∀Ω⟦l ∘ k; p⟧ ⊢Ω ∀Ω⟦l; ∀Ω⟦k; p⟧⟧).
Proof.
  pose (A := CompAdj (PredicateForallAlongAdj k) (PredicateForallAlongAdj l)).
  pose (B := PredicateForallAlongAdj (l ∘ k)). split.
  - exact (adjunct B (adj_counit A p
      ∘ InvN (PredicateReindexCompIso k l).1
        (PredicateReindexCompIso k l).2 (∀Ω⟦l; ∀Ω⟦k; p⟧⟧))).
  - exact (adjunct A (adj_counit B p
      ∘ (PredicateReindexCompIso k l).1 (∀Ω⟦l ∘ k; p⟧))).
Defined.

(** The left-adjoint comparison uses the same reindexing boundary and
    the units of the existing composite adjunction. *)

(** 左伴随比较使用同一重索引边界及既有复合伴随的单位。 *)

Definition predicate_exists_comp {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z) (p : Hom X Ω)
  : (∃Ω[l] (∃Ω[k] p) ⊢Ω ∃Ω[l ∘ k] p)
    ∧ (∃Ω[l ∘ k] p ⊢Ω ∃Ω[l] (∃Ω[k] p)).
Proof.
  pose (A := CompAdj (PredicateExistsAdj l) (PredicateExistsAdj k)).
  pose (B := PredicateExistsAdj (l ∘ k)). split.
  - exact (unadjunct A (InvN (PredicateReindexCompIso k l).1
      (PredicateReindexCompIso k l).2 (∃Ω[l ∘ k] p) ∘ adj_unit B p)).
  - exact (unadjunct B ((PredicateReindexCompIso k l).1
      (∃Ω[l] (∃Ω[k] p)) ∘ adj_unit A p)).
Defined.

(** Mutual entailment gives the specified universal identity equation. *)

(** 相互蕴含给出指定全称恒等方程。 *)

Theorem forall_along_id {X : C} (p : Hom X Ω)
  : ∀Ω⟦id[X]; p⟧ ≈ p.
Proof. exact (fst (predicate_le_eq _ _) (predicate_forall_along_id p)). Qed.

(** The existential identity comparison gives its specified equation. *)

(** 存在恒等比较给出其指定方程。 *)

Theorem exists_id {X : C} (p : Hom X Ω)
  : ∃Ω[id[X]] p ≈ p.
Proof. exact (fst (predicate_le_eq _ _) (predicate_exists_id p)). Qed.

(** Iterated universal quantification equals quantification along the composite. *)

(** 迭代全称量化等于沿复合箭头的量化。 *)

Theorem forall_along_comp {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z) (p : Hom X Ω)
  : ∀Ω⟦l; ∀Ω⟦k; p⟧⟧ ≈ ∀Ω⟦l ∘ k; p⟧.
Proof. exact (fst (predicate_le_eq _ _) (predicate_forall_along_comp k l p)). Qed.

(** Iterated existential quantification satisfies the corresponding equation. *)

(** 迭代存在量化满足对应方程。 *)

Theorem exists_comp {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z) (p : Hom X Ω)
  : ∃Ω[l] (∃Ω[k] p) ≈ ∃Ω[l ∘ k] p.
Proof. exact (fst (predicate_le_eq _ _) (predicate_exists_comp k l p)). Qed.

(** Keep the universal identity factors in an actual natural isomorphism. *)

(** 将全称恒等因子保留在实际自然同构中。 *)

Definition PredicateForallAlongIdIso (X : C)
  : PredicateForallAlongF id[X] ≅N IdF
  := PreorderNatIso (PredicateForallAlongF id[X]) IdF predicate_forall_along_id.

(** Keep the existential identity factors in the same natural interface. *)

(** 将存在恒等因子保留在同一自然接口中。 *)

Definition PredicateExistsIdIso (X : C)
  : PredicateExistsF id[X] ≅N IdF
  := PreorderNatIso (PredicateExistsF id[X]) IdF predicate_exists_id.

(** Universal quantifier composition retains both counit transposes. *)

(** 全称量词复合保留两个余单位转置。 *)

Definition PredicateForallAlongCompIso {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z)
  : PredicateForallAlongF l ∘F PredicateForallAlongF k
    ≅N PredicateForallAlongF (l ∘ k)
  := PreorderNatIso (PredicateForallAlongF l ∘F PredicateForallAlongF k)
      (PredicateForallAlongF (l ∘ k)) (predicate_forall_along_comp k l).

(** Existential quantifier composition retains both unit transposes. *)

(** 存在量词复合保留两个单位转置。 *)

Definition PredicateExistsCompIso {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z)
  : PredicateExistsF l ∘F PredicateExistsF k ≅N PredicateExistsF (l ∘ k)
  := PreorderNatIso (PredicateExistsF l ∘F PredicateExistsF k)
      (PredicateExistsF (l ∘ k)) (predicate_exists_comp k l).

(** Equal base arrows induce a universal comparison by the existing
    respectfulness law, without equality of their selected graph data. *)

(** 相等基箭头通过已有保相等律诱导全称比较，不要求选定图数据相等。 *)

Definition PredicateForallAlongEqIso {X Y : C} {k k' : Hom X Y} (E : k ≈ k')
  : PredicateForallAlongF k ≅N PredicateForallAlongF k'
  := PreorderNatIso (PredicateForallAlongF k) (PredicateForallAlongF k')
      (λ p : Hom X Ω, classified_sub_congr (forall_along_proper k k' E p p (reflexivity p))).

(** The corresponding existential comparison uses the existing image law. *)

(** 对应的存在比较使用已有像的保相等律。 *)

Definition PredicateExistsEqIso {X Y : C} {k k' : Hom X Y} (E : k ≈ k')
  : PredicateExistsF k ≅N PredicateExistsF k'
  := PreorderNatIso (PredicateExistsF k) (PredicateExistsF k')
      (λ p : Hom X Ω, classified_sub_congr (exists_predicate_proper k k' E p p (reflexivity p))).

(** ** ForallAlong Coherence

    The actual identity/composition transformations satisfy both unit
    diagrams and the association diagram in specified natural equality. *)

(** ** 全称相干性

    实际恒等／复合变换按指定自然相等满足两侧单位图与结合图。 *)

(** Quantification respects the left base unit with both presentation boundaries. *)

(** 量化保持基底左单位，并包含两个表示边界。 *)

Theorem predicate_forall_along_unit_left {X Y : C} (k : Hom X Y)
  : ((PredicateForallAlongEqIso (comp_id_l k)).1
      ∘Nv (PredicateForallAlongCompIso k id[Y]).1)
    ≈N ((CompF_id_l (PredicateForallAlongF k)).1
      ∘Nv ((PredicateForallAlongIdIso Y).1 ∘Nr PredicateForallAlongF k)).
Proof. apply preorder_nat_eq. Qed.

(** The right base unit agrees with the right functor unitor. *)

(** 基底右单位与右函子单位比较一致。 *)

Theorem predicate_forall_along_unit_right {X Y : C} (k : Hom X Y)
  : ((PredicateForallAlongEqIso (comp_id_r k)).1
      ∘Nv (PredicateForallAlongCompIso id[X] k).1)
    ≈N ((CompF_id_r (PredicateForallAlongF k)).1
      ∘Nv (PredicateForallAlongF k ∘Nl (PredicateForallAlongIdIso X).1)).
Proof. apply preorder_nat_eq. Qed.

(** Three quantifiers associate after transporting the composite base arrow. *)

(** 三个量词在运输复合基箭头后满足结合律。 *)

Theorem predicate_forall_along_association {W X Y Z : C}
    (k : Hom W X) (l : Hom X Y) (m : Hom Y Z)
  : ((PredicateForallAlongCompIso k (m ∘ l)).1
      ∘Nv ((PredicateForallAlongCompIso l m).1 ∘Nr PredicateForallAlongF k))
    ≈N (InvN (PredicateForallAlongEqIso (comp_assoc m l k)).1
        (PredicateForallAlongEqIso (comp_assoc m l k)).2
      ∘Nv (PredicateForallAlongCompIso (l ∘ k) m).1
      ∘Nv (PredicateForallAlongF m ∘Nl (PredicateForallAlongCompIso k l).1)
      ∘Nv (CompF_assoc (PredicateForallAlongF m)
        (PredicateForallAlongF l) (PredicateForallAlongF k)).1).
Proof. apply preorder_nat_eq. Qed.

(** ** Exists Coherence

    The actual identity/composition transformations satisfy both unit
    diagrams and the association diagram in specified natural equality. *)

(** ** 存在相干性

    实际恒等／复合变换按指定自然相等满足两侧单位图与结合图。 *)

(** Quantification respects the left base unit with both presentation boundaries. *)

(** 量化保持基底左单位，并包含两个表示边界。 *)

Theorem predicate_exists_unit_left {X Y : C} (k : Hom X Y)
  : ((PredicateExistsEqIso (comp_id_l k)).1
      ∘Nv (PredicateExistsCompIso k id[Y]).1)
    ≈N ((CompF_id_l (PredicateExistsF k)).1
      ∘Nv ((PredicateExistsIdIso Y).1 ∘Nr PredicateExistsF k)).
Proof. apply preorder_nat_eq. Qed.

(** The right base unit agrees with the right functor unitor. *)

(** 基底右单位与右函子单位比较一致。 *)

Theorem predicate_exists_unit_right {X Y : C} (k : Hom X Y)
  : ((PredicateExistsEqIso (comp_id_r k)).1
      ∘Nv (PredicateExistsCompIso id[X] k).1)
    ≈N ((CompF_id_r (PredicateExistsF k)).1
      ∘Nv (PredicateExistsF k ∘Nl (PredicateExistsIdIso X).1)).
Proof. apply preorder_nat_eq. Qed.

(** Three quantifiers associate after transporting the composite base arrow. *)

(** 三个量词在运输复合基箭头后满足结合律。 *)

Theorem predicate_exists_association {W X Y Z : C}
    (k : Hom W X) (l : Hom X Y) (m : Hom Y Z)
  : ((PredicateExistsCompIso k (m ∘ l)).1
      ∘Nv ((PredicateExistsCompIso l m).1 ∘Nr PredicateExistsF k))
    ≈N (InvN (PredicateExistsEqIso (comp_assoc m l k)).1
        (PredicateExistsEqIso (comp_assoc m l k)).2
      ∘Nv (PredicateExistsCompIso (l ∘ k) m).1
      ∘Nv (PredicateExistsF m ∘Nl (PredicateExistsCompIso k l).1)
      ∘Nv (CompF_assoc (PredicateExistsF m)
        (PredicateExistsF l) (PredicateExistsF k)).1).
Proof. apply preorder_nat_eq. Qed.

End QuantifierComposition.
