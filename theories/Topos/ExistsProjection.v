From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Logic.Natural
  Cat.Terminal
  Cat.Product.Core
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
  Topos.PredicateReindex
  Topos.Implication
  Topos.ImplicationLaws
  Topos.Forall
  Topos.Exists.

(** * Stable Existential Quantification Along Projections

    Quantify the truth-value upper bounds of a predicate family. This
    internal formula agrees with the existing image-based existential.
    Its substitution law gives Beck–Chevalley for product-projection
    squares and a natural comparison of the actual predicate functors. *)

(** * 沿投影的稳定存在量化

    对谓词族的真值上界作量化。此内部公式与已有基于像的存在量词一致。
    其代入律给出积投影方形的 Beck–Chevalley 律及实际谓词函子的自然比较。 *)

(** A proposed truth value bounds the family when every instance implies it. *)

(** 当每个实例都蕴含某个候选真值时，该真值是谓词族的上界。 *)

Definition projection_upper_body {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
    `{EQ : !HasEqualizer C} {X A : C} (f : Hom (X × A) Ω)
  : Hom ((X × Ω) × A) Ω
  := (f ∘ (π1 × id[A])) ⇒Ω (π2 ∘ π1).

(** Quantify the family variable while retaining its proposed upper bound. *)

(** 量化族变量，同时保留其候选上界。 *)

Definition projection_upper_bound {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
    `{HX : !HasExponential HP} `{EQ : !HasEqualizer C}
    {X A : C} (f : Hom (X × A) Ω)
  : Hom (X × Ω) Ω
  := ∀Ω[A] (projection_upper_body f).

(** Every upper bound must imply the quantified result. *)

(** 每个上界都必须蕴含所量化的结果。 *)

Definition exists_projection_body {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
    `{HX : !HasExponential HP} `{EQ : !HasEqualizer C}
    {X A : C} (f : Hom (X × A) Ω)
  : Hom (X × Ω) Ω
  := projection_upper_bound f ⇒Ω π2.

(** The internal existential formula quantifies all truth-value upper bounds. *)

(** 内部存在公式量化所有真值上界。 *)

Definition exists_projection_formula {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
    `{HX : !HasExponential HP} `{EQ : !HasEqualizer C}
    {X A : C} (f : Hom (X × A) Ω)
  : Hom X Ω
  := ∀Ω[Ω] (exists_projection_body f).

(** ** Formula Substitution

    Fix named terminal, classifier, products, relative exponentials and
    equalizers. Substitution changes only the base context, preserving
    the bound object and the truth-value variable. Pullbacks are not used. *)

(** ** 公式代入

    固定具名终对象、分类子、积、相对指数及等化子。代入仅改变基底上下文，
    保留约束对象与真值变量；这里不使用拉回。 *)

Section FormulaSubstitution.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{HP : !HasProduct C}
  `{HX : !HasExponential HP} `{EQ : !HasEqualizer C}.

(** Each formula respects the given predicate equality. *)

(** 公式保持给定的谓词相等。 *)

Global Instance projection_upper_body_proper {X A : C}
  : Proper (≈[X × A, Ω] ==> ≈[(X × Ω) × A, Ω]) projection_upper_body.
Proof. intros f g H. unfold projection_upper_body. rewrite H. reflexivity. Qed.

(** Universal quantification preserves this respectfulness. *)

(** 全称量化保持此保相等性。 *)

Global Instance projection_upper_bound_proper {X A : C}
  : Proper (≈[X × A, Ω] ==> ≈[X × Ω, Ω]) projection_upper_bound.
Proof. intros f g H. unfold projection_upper_bound. rewrite H. reflexivity. Qed.

(** The implication body respects predicate equality. *)

(** 蕴含公式体保持谓词相等。 *)

Global Instance exists_projection_body_proper {X A : C}
  : Proper (≈[X × A, Ω] ==> ≈[X × Ω, Ω]) exists_projection_body.
Proof. intros f g H. unfold exists_projection_body. rewrite H. reflexivity. Qed.

(** The complete formula respects predicate equality. *)

(** 完整公式保持谓词相等。 *)

Global Instance exists_projection_formula_proper {X A : C}
  : Proper (≈[X × A, Ω] ==> ≈[X, Ω]) exists_projection_formula.
Proof. intros f g H. unfold exists_projection_formula. rewrite H. reflexivity. Qed.

(** The family upper bound commutes with a change of base context. *)

(** 族上界与基底上下文变换相容。 *)

Theorem projection_upper_bound_comp {X Y A : C}
    (f : Hom (Y × A) Ω) (k : Hom X Y)
  : projection_upper_bound f ∘ (k × id[Ω])
    ≈ projection_upper_bound (f ∘ (k × id[A])).
Proof.
  unfold projection_upper_bound. rewrite forall_predicate_comp.
  apply forall_predicate_proper. unfold projection_upper_body.
  rewrite implication_comp, !comp_assoc, !cross_η,
    !product_comp_r, !comp_assoc, !product_β1, !product_β2, !comp_id_l.
  reflexivity.
Qed.

(** The complete internal formula commutes with base substitution. *)

(** 完整内部公式与基底代入相容。 *)

Theorem exists_projection_formula_comp {X Y A : C}
    (f : Hom (Y × A) Ω) (k : Hom X Y)
  : exists_projection_formula f ∘ k
    ≈ exists_projection_formula (f ∘ (k × id[A])).
Proof.
  unfold exists_projection_formula. rewrite forall_predicate_comp.
  apply forall_predicate_proper. unfold exists_projection_body.
  rewrite implication_comp, projection_upper_bound_comp.
  apply implication_proper; [reflexivity |].
  rewrite cross_η, product_β2, comp_id_l. reflexivity.
Qed.

(** Instantiate the variable upper bound by a predicate on the base. *)

(** 用基底上的谓词实例化可变上界。 *)

Theorem exists_projection_body_instantiate {X A : C}
    (f : Hom (X × A) Ω) (q : Hom X Ω)
  : exists_projection_body f ∘ ⟨id[X], q⟩
    ≈ (∀Ω[A] (f ⇒Ω (q ∘ π1))) ⇒Ω q.
Proof.
  unfold exists_projection_body, projection_upper_bound.
  rewrite implication_comp, forall_predicate_comp, product_β2.
  apply implication_proper; [| reflexivity].
  apply forall_predicate_proper. unfold projection_upper_body.
  rewrite implication_comp, !comp_assoc, !cross_η,
    !product_comp_r, !comp_assoc, !product_β1, !product_β2,
    !comp_id_l.
  assert (E : ⟨(π1 : Hom (X × A) X), π2⟩ ≈ id[X × A]).
  { symmetry. apply product_pair_unique. split; apply comp_id_r. }
  rewrite E, comp_id_r. reflexivity.
Qed.

End FormulaSubstitution.

(** ** Introduction, Elimination and the Image Comparison

    Add chosen pullbacks for Type-valued entailment. Exchange and
    quantifier instantiation supply actual introduction and leastness
    factors, then identify the formula with the existing image choice. *)

(** ** 引入、消去及与像的比较

    为 Type 值蕴含增加选定拉回。交换与量词实例化给出实际引入及最小性因子，
    随后将公式与已有像选择识别为等价。 *)

Section ProjectionExistentials.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}
  `{EQ : !HasEqualizer C}.

(** A supplied family member evaluates any proposed universal upper bound.
    Explicit respectful transport keeps the comparison factor reducible. *)

(** 给定的族成员可对任意候选全称上界求值；显式保相等运输使比较因子可归约。 *)

Definition predicate_projection_upper_instantiate {X A Z : C}
    (f : Hom (X × A) Ω) (u : Hom Z (X × A)) (q : Hom Z Ω)
  : projection_upper_bound f ∘ ⟨π1 ∘ u, q⟩ ⊢Ω (f ∘ u) ⇒Ω q.
Proof.
  pose (c := ⟨π1 ∘ u, q⟩).
  pose (E := forall_predicate_comp A (projection_upper_body f) c).
  pose (H := predicate_forall_instantiate A
    (projection_upper_body f ∘ (c × id[A])) (π2 ∘ u)).
  assert (K : (projection_upper_body f ∘ (c × id[A])) ∘ ⟨id[Z], π2 ∘ u⟩
    ≈ (f ∘ u) ⇒Ω q).
  { unfold projection_upper_body, c.
    rewrite !implication_comp, !comp_assoc, !cross_η,
      !product_comp_r, !comp_assoc, !product_β1, !product_β2,
      !comp_id_l, !comp_id_r, <- product_η. reflexivity. }
  exact (predicate_le_trans (fst (classified_sub_congr E))
    (predicate_le_trans H (fst (classified_sub_congr K)))).
Defined.

(** Every instance introduces the internal existential formula. *)

(** 每个实例都可引入内部存在公式。 *)

Definition predicate_exists_projection_intro {X A : C} (f : Hom (X × A) Ω)
  : f ⊢Ω exists_projection_formula f ∘ π1.
Proof.
  pose (p := (π1 : Hom ((X × A) × Ω) (X × A))).
  pose (q := (π2 : Hom ((X × A) × Ω) Ω)).
  pose (c := ⟨π1 ∘ p, q⟩).
  pose (H := fst (predicate_implication_exchange
    (projection_upper_bound f ∘ c) (f ∘ p) q)
    (predicate_projection_upper_instantiate f p q)).
  assert (E : exists_projection_body f ∘ (π1 × id[Ω])
    ≈ (projection_upper_bound f ∘ c) ⇒Ω q).
  { unfold exists_projection_body, c, p, q.
    rewrite implication_comp, cross_η, product_β2, comp_id_l.
    reflexivity. }
  pose (L := predicate_le_trans H (snd (classified_sub_congr E))).
  pose (U := predicate_forall_universal Ω f
    (exists_projection_body f ∘ (π1 × id[Ω]))).
  pose (F := forall_predicate_comp Ω (exists_projection_body f)
    (π1 : Hom (X × A) X)).
  exact (predicate_le_trans (fst U L) (snd (classified_sub_congr F))).
Defined.

(** An upper bound on every family member bounds the internal formula. *)

(** 若一个谓词是每个族成员的上界，它也是内部公式的上界。 *)

Definition predicate_exists_projection_least {X A : C} (f : Hom (X × A) Ω)
    (q : Hom X Ω) (H : f ⊢Ω q ∘ π1)
  : exists_projection_formula f ⊢Ω q.
Proof.
  assert (T : ∀Ω[A] (f ⇒Ω (q ∘ π1)) ≈ truth ∘ !).
  { apply (snd (forall_predicate_true A _)).
    exact (snd (implication_entailment f (q ∘ π1)) H). }
  assert (E : exists_projection_body f ∘ ⟨id[X], q⟩ ≈ q).
  { rewrite exists_projection_body_instantiate, T. apply implication_truth. }
  exact (predicate_le_trans
    (predicate_forall_instantiate Ω (exists_projection_body f) q)
    (fst (classified_sub_congr E))).
Defined.

(** The internal formula has the same projection adjunction, retaining
    the introduction, substitution and leastness maps. *)

(** 内部公式具有同一投影伴随，保留引入、代入及最小性映射。 *)

Definition predicate_exists_projection_universal {X A : C}
    (f : Hom (X × A) Ω) (q : Hom X Ω)
  : exists_projection_formula f ⊢Ω q ↔ f ⊢Ω q ∘ π1.
Proof.
  split.
  - intros H. exact (predicate_le_trans (predicate_exists_projection_intro f)
      (predicate_le_subst π1 H)).
  - apply predicate_exists_projection_least.
Defined.

(** This formula describes the previously selected image existential;
    it does not add another chosen quantifier or identify factor records. *)

(** 此公式描述先前选定的像存在量词，不增加另一个选定量词，也不识别因子记录。 *)

Theorem exists_projection_as_formula {X A : C} (f : Hom (X × A) Ω)
  : ∃Ω[(π1 : Hom (X × A) X)] f ≈ exists_projection_formula f.
Proof.
  apply (fst (predicate_le_eq _ _)). split.
  - apply (snd (predicate_exists_universal π1 f _)).
    apply predicate_exists_projection_intro.
  - apply predicate_exists_projection_least. apply predicate_exists_intro.
Qed.

End ProjectionExistentials.

(** ** Base Change and Coherent Predicate Functors

    Use the equalizers derived from the same products and pullbacks to
    express the image existential internally. Its substitution equation
    supplies projection Beck–Chevalley without an extra equalizer choice.
    The actual comparison maps and their pastings remain Type-valued data. *)

(** ** 基变换与相干谓词函子

    使用由同一积和拉回导出的等化子，内部表达像存在量词。其代入方程给出
    投影 Beck–Chevalley 律，不增加等化子选择。实际比较映射及其拼接保持为
    Type 值数据。 *)

Section ProjectionBaseChange.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Let EQ : HasEqualizer C := @ProductPullbackEqualizer C HP PB.
Local Existing Instance EQ.

(** Existential quantification commutes with base change in the canonical
    product-projection square. The bound object is unchanged. *)

(** 在典范积投影方形中，存在量化与基变换相容，约束对象保持不变。 *)

Theorem exists_projection_comp {X Y A : C}
    (f : Hom (Y × A) Ω) (k : Hom X Y)
  : (∃Ω[(π1 : Hom (Y × A) Y)] f) ∘ k
    ≈ ∃Ω[(π1 : Hom (X × A) X)] (f ∘ (k × id[A])).
Proof.
  rewrite (exists_projection_as_formula f),
    (exists_projection_as_formula (f ∘ (k × id[A]))).
  apply exists_projection_formula_comp.
Qed.

(** The projection square commutes as a natural isomorphism of actual
    predicate functors. Retain both classifier-reflection factors. *)

(** 投影方形以实际谓词函子之间的自然同构交换，保留分类反射的两个因子。 *)

Definition PredicateExistsProjectionBCIso (A : C) {X Y : C} (k : Hom X Y)
  : PredicateReindexF k ∘F PredicateExistsF (π1 : Hom (Y × A) Y)
    ≅N PredicateExistsF (π1 : Hom (X × A) X) ∘F PredicateReindexF (k × id[A])
  := PreorderNatIso
      (PredicateReindexF k ∘F PredicateExistsF (π1 : Hom (Y × A) Y))
      (PredicateExistsF (π1 : Hom (X × A) X) ∘F PredicateReindexF (k × id[A]))
      (λ f, classified_sub_congr (exists_projection_comp f k)).

(** The forward comparison is exactly the selected classification factor. *)

(** 正向比较恰为选定的分类因子。 *)

Definition predicate_exists_projection_bc_data (A : C) {X Y : C}
    (k : Hom X Y) (f : Hom (Y × A) Ω)
  : (PredicateExistsProjectionBCIso A k).1 f
    = fst (classified_sub_congr (exists_projection_comp f k))
  := eq_refl.

(** The general inverse construction preserves the other selected factor. *)

(** 一般取逆构造保留另一个选定因子。 *)

Definition predicate_exists_projection_bc_inv_data (A : C) {X Y : C}
    (k : Hom X Y) (f : Hom (Y × A) Ω)
  : InvN (PredicateExistsProjectionBCIso A k).1
      (PredicateExistsProjectionBCIso A k).2 f
    = snd (classified_sub_congr (exists_projection_comp f k))
  := eq_refl.

(** Paste two base-change factors, including the base associativity and
    product-composition boundaries. No native witness equality is used. *)

(** 拼接两个基变换因子，并包含基底结合及积复合边界；不使用见证的原生相等。 *)

Definition predicate_exists_projection_paste (A : C) {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z) (f : Hom (Z × A) Ω)
  : (∃Ω[(π1 : Hom (Z × A) Z)] f) ∘ (l ∘ k)
    ⊢Ω ∃Ω[(π1 : Hom (X × A) X)] (f ∘ ((l ∘ k) × id[A])).
Proof.
  assert (E : (f ∘ (l × id[A])) ∘ (k × id[A])
    ≈ f ∘ ((l ∘ k) × id[A])).
  { rewrite comp_assoc, <- cross_comp, comp_id_l. reflexivity. }
  assert (K : ∃Ω[(π1 : Hom (X × A) X)] ((f ∘ (l × id[A])) ∘ (k × id[A]))
    ≈ ∃Ω[(π1 : Hom (X × A) X)] (f ∘ ((l ∘ k) × id[A]))).
  { rewrite E. reflexivity. }
  exact (predicate_le_trans
    (snd (classified_sub_congr
      (predicate_reindex_comp k l (∃Ω[(π1 : Hom (Z × A) Z)] f))))
    (predicate_le_trans
      (predicate_le_subst k ((PredicateExistsProjectionBCIso A l).1 f))
      (predicate_le_trans
        ((PredicateExistsProjectionBCIso A k).1 (f ∘ (l × id[A])))
        (fst (classified_sub_congr K))))).
Defined.

(** These pasted components form an actual natural transformation with
    the same endpoints as the direct composite-square comparison. *)

(** 这些拼接分量形成实际自然变换，其端点与直接复合方形比较相同。 *)

Definition PredicateExistsProjectionPasteN (A : C) {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z)
  : PredicateReindexF (l ∘ k) ∘F PredicateExistsF (π1 : Hom (Z × A) Z)
    ⇒ PredicateExistsF (π1 : Hom (X × A) X)
      ∘F PredicateReindexF ((l ∘ k) × id[A])
  := PreorderN
      (PredicateReindexF (l ∘ k) ∘F PredicateExistsF (π1 : Hom (Z × A) Z))
      (PredicateExistsF (π1 : Hom (X × A) X)
        ∘F PredicateReindexF ((l ∘ k) × id[A]))
      (predicate_exists_projection_paste A k l).

(** Pasting agrees with direct base change in specified natural equality. *)

(** 拼接与直接基变换按指定自然相等一致。 *)

Theorem predicate_exists_projection_pasting (A : C) {X Y Z : C}
    (k : Hom X Y) (l : Hom Y Z)
  : PredicateExistsProjectionPasteN A k l
    ≈N (PredicateExistsProjectionBCIso A (l ∘ k)).1.
Proof. apply preorder_nat_eq. Qed.

(** Normalize the identity square around its selected comparison factor. *)

(** 围绕选定比较因子，正规化恒等方形。 *)

Definition predicate_exists_projection_unit_path (A X : C) (f : Hom (X × A) Ω)
  : ∃Ω[(π1 : Hom (X × A) X)] f ⊢Ω ∃Ω[(π1 : Hom (X × A) X)] f.
Proof.
  assert (E : ∃Ω[(π1 : Hom (X × A) X)] (f ∘ (id[X] × id[A]))
    ≈ ∃Ω[(π1 : Hom (X × A) X)] f).
  { rewrite cross_id, comp_id_r. reflexivity. }
  exact (predicate_le_trans
    (snd (classified_sub_congr (comp_id_r (∃Ω[(π1 : Hom (X × A) X)] f))))
    (predicate_le_trans ((PredicateExistsProjectionBCIso A id[X]).1 f)
      (fst (classified_sub_congr E)))).
Defined.

(** Keep the normalized identity-square factors as a natural endomorphism. *)

(** 将正规化恒等方形因子保留为自然自态射。 *)

Definition PredicateExistsProjectionUnitN (A X : C)
  : PredicateExistsF (π1 : Hom (X × A) X)
    ⇒ PredicateExistsF (π1 : Hom (X × A) X)
  := PreorderN (PredicateExistsF (π1 : Hom (X × A) X))
      (PredicateExistsF (π1 : Hom (X × A) X))
      (predicate_exists_projection_unit_path A X).

(** Identity-square normalization is the identity in natural equality. *)

(** 恒等方形的正规化按自然相等为恒等。 *)

Theorem predicate_exists_projection_unit (A X : C)
  : PredicateExistsProjectionUnitN A X
    ≈N IdN.
Proof. apply preorder_nat_eq. Qed.

End ProjectionBaseChange.
