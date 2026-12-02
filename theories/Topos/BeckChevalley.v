From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Logic.Natural
  Cat.Terminal
  Cat.Product.Core
  Cat.ProductPullback
  Cat.Exponential.Core
  Cat.Equalizer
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
  Topos.Forall
  Topos.ForallAdjunction
  Topos.ForallAlong
  Topos.Exists
  Topos.ExistsProjection.

(** * Quantifier Base Change for Supplied Pullback Squares

    A pullback classifies the substituted graph relation. Restricting to
    that graph gives universal Beck–Chevalley directly. Transposition
    through the existing two adjoints gives existential Beck–Chevalley.
    The supplied square and its mediators remain data throughout. *)

(** * 给定拉回方形上的量词基变换

    拉回分类代入后的图关系。限制到该图关系可直接给出全称 Beck–Chevalley，
    再通过既有两侧伴随转置得到存在 Beck–Chevalley。
    全程保留给定方形及其中介作为数据。 *)

(** ** Restricting a Substituted Graph

    Fix classifier, products, pullbacks and equalizers over the same
    terminal choice. A supplied candidate pullback provides the actual
    factors; no equality of chosen pullback objects is assumed. *)

(** ** 限制代入后的图关系

    在同一终对象选择上固定分类子、积、拉回及等化子。
    给定候选拉回提供实际因子，不假定选定拉回对象相等。 *)

Section PullbackGraphs.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
  `{PB : !HasPullback C} `{EQ : !HasEqualizer C}.

(** The given pullback supplies the universal cone over the subobject
    classified by the substituted graph. Its chosen mediator is retained. *)

(** 给定拉回提供代入图关系的分类子对象上的泛锥，保留其选定中介。 *)

Definition pullback_graph_cone {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : ∃ a : Hom (ClassifiedSub (graph_predicate f ∘ (k × id[X]))) P,
      is_unique (λ a,
        u ∘ a ≈ π2 ∘ ClassifiedSub (graph_predicate f ∘ (k × id[X]))
        ∧ v ∘ a ≈ π1 ∘ ClassifiedSub (graph_predicate f ∘ (k × id[X]))) a.
Proof.
  pose (g := graph_predicate f ∘ (k × id[X])).
  assert (T : π1 ∘ ((k × id[X]) ∘ ClassifiedSub g)
    ≈ (f ∘ π2) ∘ ((k × id[X]) ∘ ClassifiedSub g)).
  { apply (fst (graph_predicate_true f _)). rewrite <- comp_assoc.
    exact (fst (predicate_le_truth g g) (predicate_le_refl g)). }
  rewrite !cross_η, !comp_assoc, !product_comp_r,
    !comp_assoc, !product_β1, !product_β2, !comp_id_l in T.
  exact (snd H _ (π2 ∘ ClassifiedSub g) (π1 ∘ ClassifiedSub g) (symmetry T)).
Defined.

(** Read the actual mediator of that cone, without using the ambient
    pullback choice as a replacement for the supplied square. *)

(** 读取该锥的实际中介，不以环境拉回选择替换给定方形。 *)

Definition pullback_graph_lift {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : Hom (ClassifiedSub (graph_predicate f ∘ (k × id[X]))) P
  := (pullback_graph_cone H).1.

(** The first leg recovers the source coordinate of the graph. *)

(** 第一条边恢复图关系的源坐标。 *)

Theorem pullback_graph_lift_β1 {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : u ∘ pullback_graph_lift H
    ≈ π2 ∘ ClassifiedSub (graph_predicate f ∘ (k × id[X])).
Proof. exact (fst (this (pullback_graph_cone H).2)). Qed.

(** The second leg recovers its substituted base coordinate. *)

(** 第二条边恢复其代入后的基底坐标。 *)

Theorem pullback_graph_lift_β2 {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : v ∘ pullback_graph_lift H
    ≈ π1 ∘ ClassifiedSub (graph_predicate f ∘ (k × id[X])).
Proof. exact (snd (this (pullback_graph_cone H).2)). Qed.

(** Uniqueness compares two supplied universal witnesses in hom equality;
    their chosen native mediators and proof records need not coincide. *)

(** 唯一性按 Hom 相等比较两个给定泛见证，不要求其原生中介或证明记录相同。 *)

Theorem pullback_graph_lift_choice {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H K : is_pullback f k P u v)
  : pullback_graph_lift H ≈ pullback_graph_lift K.
Proof.
  apply (pullback_hom_ext H).
  - rewrite !pullback_graph_lift_β1. reflexivity.
  - rewrite !pullback_graph_lift_β2. reflexivity.
Qed.

(** Entailment under the substituted graph is entailment on the given
    pullback. The reverse map substitutes the retained graph lift;
    the forward map uses the classifier's actual factor into the graph. *)

(** 在代入后的图关系之下蕴含，等价于在给定拉回上蕴含。
    反向映射代入保留的图提升，正向映射使用分类子给出的实际图因子。 *)

Definition predicate_pullback_graph_restriction {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (r : Hom Z Ω) (q : Hom X Ω)
  : (r ∘ π1) ∧Ω (graph_predicate f ∘ (k × id[X])) ⊢Ω q ∘ π2
    ↔ r ∘ v ⊢Ω q ∘ u.
Proof.
  pose (g := graph_predicate f ∘ (k × id[X])).
  assert (B : is_factored_through (ClassifiedSub g) ⟨v, u⟩).
  { apply (fst (classifier_char_factor (sub_mono _ (ClassifiedSub g)) ⟨v, u⟩)).
    rewrite classified_sub_char. unfold g. rewrite comp_assoc.
    apply (snd (graph_predicate_true f _)).
    rewrite !cross_η, !comp_assoc, !product_comp_r,
      !comp_assoc, !product_β1, !product_β2, !comp_id_l.
    rewrite <- (fst H). reflexivity. }
  pose (R := predicate_le_restriction g (r ∘ π1) (q ∘ π2)).
  pose (S := classified_sub_congr (conjunction_comm (r ∘ π1) g)). split.
  - intros K.
    pose (L := predicate_le_subst B.1 (fst R
      (predicate_le_trans (snd S) K))).
    assert (Er : ((r ∘ π1) ∘ ClassifiedSub g) ∘ B.1 ≈ r ∘ v).
    { rewrite comp_assoc, <- B.2, comp_assoc, product_β1. reflexivity. }
    assert (Eq : ((q ∘ π2) ∘ ClassifiedSub g) ∘ B.1 ≈ q ∘ u).
    { rewrite comp_assoc, <- B.2, comp_assoc, product_β2. reflexivity. }
    exact (fst (predicate_le_proper _ _ Er _ _ Eq) L).
  - intros K.
    pose (L := predicate_le_subst (pullback_graph_lift H) K).
    assert (Er : (r ∘ v) ∘ pullback_graph_lift H
      ≈ (r ∘ π1) ∘ ClassifiedSub g).
    { rewrite !comp_assoc, pullback_graph_lift_β2. reflexivity. }
    assert (Eq : (q ∘ u) ∘ pullback_graph_lift H
      ≈ (q ∘ π2) ∘ ClassifiedSub g).
    { rewrite !comp_assoc, pullback_graph_lift_β1. reflexivity. }
    exact (predicate_le_trans (fst S)
      (snd R (fst (predicate_le_proper _ _ Er _ _ Eq) L))).
Defined.

End PullbackGraphs.

(** ** Universal and Existential Base Change

    Use named terminal, classifier, pullback, product and relative
    exponential choices. Derive the equalizers for the existing graph
    formula from those same products and pullbacks. *)

(** ** 全称与存在基变换

    使用具名终对象、分类子、拉回、积及相对指数选择。
    从同一积与拉回导出既有图公式所需的等化子。 *)

Section QuantifierBaseChange.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Let EQ : HasEqualizer C := @ProductPullbackEqualizer C HP PB.
Local Existing Instance EQ.

(** The substituted universal has the original restriction correspondence
    over the supplied pullback square, with actual maps in both directions. *)

(** 代入后的全称量词在给定拉回方形上具有原有限制对应，两个方向均为实际映射。 *)

Definition predicate_forall_base_change_universal {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (r : Hom Z Ω) (q : Hom X Ω)
  : r ⊢Ω (∀Ω⟦f; q⟧) ∘ k ↔ r ∘ v ⊢Ω q ∘ u.
Proof.
  pose (b := (graph_predicate f ∘ (k × id[X])) ⇒Ω (q ∘ π2)).
  assert (E : (∀Ω⟦f; q⟧) ∘ k ≈ ∀Ω[X] b).
  { unfold forall_along, b. fold EQ.
    rewrite forall_predicate_comp. apply forall_predicate_proper.
    rewrite implication_comp. apply implication_proper; [reflexivity |].
    rewrite comp_assoc, cross_η, product_β2, comp_id_l. reflexivity. }
  pose (F := predicate_forall_universal X r b).
  pose (I := predicate_implication_universal
    (r ∘ π1) (graph_predicate f ∘ (k × id[X])) (q ∘ π2)).
  pose (G := predicate_pullback_graph_restriction H r q). split.
  - intros K. exact (fst G (snd I (snd F
      (predicate_le_trans K (fst (classified_sub_congr E)))))).
  - intros K. exact (predicate_le_trans (fst F (fst I (snd G K)))
      (snd (classified_sub_congr E))).
Defined.

(** Retain the two actual universal base-change factors supplied by
    restriction and the right adjunction. *)

(** 保留由限制与右伴随提供的两个实际全称基变换因子。 *)

Definition predicate_forall_base_change {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : ((∀Ω⟦f; q⟧) ∘ k ⊢Ω ∀Ω⟦v; q ∘ u⟧)
    ∧ (∀Ω⟦v; q ∘ u⟧ ⊢Ω (∀Ω⟦f; q⟧) ∘ k).
Proof.
  split.
  - apply (fst (predicate_forall_along_universal v _ (q ∘ u))).
    exact (fst (predicate_forall_base_change_universal H _ q)
      (predicate_le_refl _)).
  - apply (snd (predicate_forall_base_change_universal H _ q)).
    apply predicate_forall_along_eval.
Defined.

(** Mutual entailment yields the specified universal Beck–Chevalley equation. *)

(** 相互蕴含给出指定的全称 Beck–Chevalley 方程。 *)

Theorem forall_base_change {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : (∀Ω⟦f; q⟧) ∘ k ≈ ∀Ω⟦v; q ∘ u⟧.
Proof.
  exact (fst (predicate_le_eq _ _) (predicate_forall_base_change H q)).
Qed.

(** Transpose the universal comparison around the existing adjunctions.
    Exchanging the given square's cone legs retains its original mediator;
    it does not select a second pullback. *)

(** 围绕既有伴随转置全称比较。交换给定方形的锥边时保留原中介，
    不另选第二个拉回。 *)

Definition predicate_exists_base_change_universal {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω) (r : Hom Z Ω)
  : (∃Ω[f] q) ∘ k ⊢Ω r ↔ q ∘ u ⊢Ω r ∘ v.
Proof.
  assert (S : is_pullback k f P v u).
  { split; [symmetry; exact (fst H) |].
    intros R a b Hab.
    destruct (snd H R b a (symmetry Hab)) as [h [[Hu Hv] Hunique]].
    exists h. split; [split; assumption |].
    intros h' [Hv' Hu']. apply Hunique. split; assumption. }
  pose (F := predicate_forall_along_universal k (∃Ω[f] q) r).
  pose (E := predicate_exists_universal f q (∀Ω⟦k; r⟧)).
  pose (B := predicate_forall_base_change S r).
  pose (U := predicate_forall_along_universal u q (r ∘ v)). split.
  - intros K. exact (snd U (predicate_le_trans (fst E (fst F K))
      (fst B))).
  - intros K. exact (snd F (snd E (predicate_le_trans (fst U K)
      (snd B)))).
Defined.

(** Retain the existential comparison maps obtained from the same
    transposition, rather than selecting new factors by equality reflection. *)

(** 保留由同一转置所得的存在比较映射，不通过相等反射另选因子。 *)

Definition predicate_exists_base_change {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : ((∃Ω[f] q) ∘ k ⊢Ω ∃Ω[v] (q ∘ u))
    ∧ (∃Ω[v] (q ∘ u) ⊢Ω (∃Ω[f] q) ∘ k).
Proof.
  split.
  - apply (snd (predicate_exists_base_change_universal H q _)).
    apply predicate_exists_intro.
  - apply (snd (predicate_exists_universal v (q ∘ u) _)).
    exact (fst (predicate_exists_base_change_universal H q _)
      (predicate_le_refl _)).
Defined.

(** Mutual entailment gives the existential Beck–Chevalley equation. *)

(** 相互蕴含给出存在 Beck–Chevalley 方程。 *)

Theorem exists_base_change {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : (∃Ω[f] q) ∘ k ≈ ∃Ω[v] (q ∘ u).
Proof.
  exact (fst (predicate_le_eq _ _) (predicate_exists_base_change H q)).
Qed.

(** Keep the universal comparison as an isomorphism of actual predicate
    functors, including their selected arrow maps. *)

(** 将全称比较保留为实际谓词函子的同构，包含其选定箭头映射。 *)

Definition PredicateForallBCIso {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : PredicateReindexF k ∘F PredicateForallAlongF f
    ≅N PredicateForallAlongF v ∘F PredicateReindexF u
  := PreorderNatIso (PredicateReindexF k ∘F PredicateForallAlongF f)
      (PredicateForallAlongF v ∘F PredicateReindexF u)
      (predicate_forall_base_change H).

(** Keep the existential comparison with its own selected factors. *)

(** 保留存在比较及其选定因子。 *)

Definition PredicateExistsBCIso {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v)
  : PredicateReindexF k ∘F PredicateExistsF f
    ≅N PredicateExistsF v ∘F PredicateReindexF u
  := PreorderNatIso (PredicateReindexF k ∘F PredicateExistsF f)
      (PredicateExistsF v ∘F PredicateReindexF u)
      (predicate_exists_base_change H).

(** The universal forward comparison is the retained adjunction factor. *)

(** 全称正向比较就是保留的伴随因子。 *)

Definition predicate_forall_bc_data {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : (PredicateForallBCIso H).1 q
    = fst (predicate_forall_base_change H q)
  := eq_refl.

(** The universal inverse retains the reverse restriction factor. *)

(** 全称逆比较保留反向限制因子。 *)

Definition predicate_forall_bc_inv_data {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : InvN (PredicateForallBCIso H).1 (PredicateForallBCIso H).2 q
    = snd (predicate_forall_base_change H q)
  := eq_refl.

(** The existential forward comparison is its retained transposed factor. *)

(** 存在正向比较就是保留的转置因子。 *)

Definition predicate_exists_bc_data {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : (PredicateExistsBCIso H).1 q
    = fst (predicate_exists_base_change H q)
  := eq_refl.

(** The existential inverse retains the other transposed factor. *)

(** 存在逆比较保留另一个转置因子。 *)

Definition predicate_exists_bc_inv_data {X Y Z P : C}
    {f : Hom X Y} {k : Hom Z Y} {u : Hom P X} {v : Hom P Z}
    (H : is_pullback f k P u v) (q : Hom X Ω)
  : InvN (PredicateExistsBCIso H).1 (PredicateExistsBCIso H).2 q
    = snd (predicate_exists_base_change H q)
  := eq_refl.

(** On the canonical product square, the new existential comparison
    agrees naturally with the already selected projection comparison. *)

(** 在典范积方形上，新的存在比较与已选定投影比较自然一致。 *)

Theorem predicate_exists_bc_projection (A : C) {X Y : C} (k : Hom X Y)
  : (PredicateExistsBCIso (product_projection_pullback k A)).1
    ≈N (PredicateExistsProjectionBCIso A k).1.
Proof. apply preorder_nat_eq. Qed.

(** The two presentations of projection forall are naturally isomorphic,
    keeping the factors supplied by the existing predicate equation. *)

(** 投影全称量词的两种表示自然同构，保留已有谓词方程提供的因子。 *)

Definition PredicateForallProjectionIso (A X : C)
  : PredicateForallAlongF (π1 : Hom (X × A) X) ≅N PredicateForallF A X
  := PreorderNatIso (PredicateForallAlongF (π1 : Hom (X × A) X))
      (PredicateForallF A X)
      (λ q, classified_sub_congr (forall_along_projection A X q)).

(** The original projection substitution equation gives its own natural
    base-change comparison for the original quantifier functors. *)

(** 原投影代入方程给出原量词函子的自然基变换比较。 *)

Definition PredicateForallProjectionBCIso (A : C) {X Y : C} (k : Hom X Y)
  : PredicateReindexF k ∘F PredicateForallF A Y
    ≅N PredicateForallF A X ∘F PredicateReindexF (k × id[A])
  := PreorderNatIso (PredicateReindexF k ∘F PredicateForallF A Y)
      (PredicateForallF A X ∘F PredicateReindexF (k × id[A]))
      (λ q, classified_sub_congr (forall_predicate_comp A q k)).

(** The arbitrary-square universal comparison agrees with the original
    projection square after both quantifier-presentation boundaries. *)

(** 任意方形的全称比较在两端经过量词表示边界后，与原投影方形比较一致。 *)

Theorem predicate_forall_bc_projection (A : C) {X Y : C} (k : Hom X Y)
  : (PredicateForallBCIso (product_projection_pullback k A)).1
    ≈N ((InvN (PredicateForallProjectionIso A X).1
          (PredicateForallProjectionIso A X).2
          ∘Nr PredicateReindexF (k × id[A]))
      ∘Nv ((PredicateForallProjectionBCIso A k).1
        ∘Nv (PredicateReindexF k ∘Nl (PredicateForallProjectionIso A Y).1))).
Proof. apply preorder_nat_eq. Qed.

End QuantifierBaseChange.
