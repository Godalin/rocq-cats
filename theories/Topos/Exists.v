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
  Cat.Pullback
  Cat.Morphism
  Cat.Subobject
  Cat.SubobjectIntersection
  Cat.Limit.Finite
  Topos.Sub
  Topos.Representation
  Topos.Conjunction
  Topos.PredicateOrder
  Topos.PredicateCategory
  Topos.Implication
  Topos.Image.

(** * Existential Quantification by Images

    Take the image of a classified subobject followed by an arbitrary
    base arrow. Its least-subobject property and the existing inverse-image
    correspondence give a Type-valued left adjunction to substitution.
    The Heyting adjunction then gives Frobenius without an image-stability
    assumption or any additional chosen structure. *)

(** * 由像构造存在量化

    对分类子对象与任意基底箭头的复合取像。其最小子对象性质与已有逆像对应
    给出代入的 Type 值左伴随。随后由 Heyting 伴随得到 Frobenius 律，
    不假定像的稳定性，也不增加选定结构。 *)

(** Quantify a predicate along a base arrow using the previously chosen
    image predicate of its classified subobject's composite. *)

(** 沿基底箭头量化谓词，使用其分类子对象复合的既有选定像谓词。 *)

Definition exists_predicate {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
    `{HP : !HasProduct C} `{HE : !HasExponential HP}
    {X Y : C} (k : Hom X Y) (f : Hom X Ω)
  : Hom Y Ω
  := image_predicate (k ∘ ClassifiedSub f).

Notation "'∃Ω[' k ']' f" := (exists_predicate k f)
  (at level 35, f at next level)
  : hom_scope.

(** ** Entailment and the Left Adjunction

    Fix named terminal, classifier, pullback, product and relative
    exponential choices. Compose existing image and inverse-image
    correspondences; all entailments retain actual factors. No complete
    topos bundle, initial object, choice or natural numbers are required. *)

(** ** 蕴含与左伴随

    固定具名终对象、分类子、拉回、积和相对指数选择。复合已有像与逆像对应，
    所有蕴含均保留实际因子。不需要完整拓扑斯包、始对象、选择或自然数。 *)

Section ExistentialQuantification.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HE : !HasExponential HP}.

(** Existential quantification is left adjoint to substitution. The
    forward map uses the image factor and the selected inverse-image
    comparison; the reverse map uses image minimality. *)

(** 存在量化是代入的左伴随。正向映射使用像因子及选定逆像比较，
    反向映射使用像的最小性。 *)

Definition predicate_exists_universal {X Y : C} (k : Hom X Y)
    (f : Hom X Ω) (q : Hom Y Ω)
  : ∃Ω[k] f ⊢Ω q ↔ f ⊢Ω q ∘ k.
Proof.
  pose (U := topos_image_universal (k ∘ ClassifiedSub f) (ClassifiedSub q)).
  pose (V := sub_inverse_factor k (ClassifiedSub f) (ClassifiedSub q)).
  pose (E := classified_sub_precomp k q). split.
  - intros H. exact (sub_factor_comp (snd V (fst U H)) (snd E)).
  - intros H. exact (snd U (fst V (sub_factor_comp H (fst E)))).
Defined.

(** Every witness of a predicate introduces its existential image after
    substitution, retaining the forward universal-property factor. *)

(** 谓词的每个见证在代入后引入其存在像，保留泛性质的正向因子。 *)

Definition predicate_exists_intro {X Y : C} (k : Hom X Y) (f : Hom X Ω)
  : f ⊢Ω (∃Ω[k] f) ∘ k
  := fst (predicate_exists_universal k f (∃Ω[k] f))
      (predicate_le_refl (∃Ω[k] f)).

(** Existentially quantifying a substituted predicate entails the
    original predicate, by the reverse universal-property factor. *)

(** 对代入的谓词作存在量化，得到蕴含原谓词的泛性质反向因子。 *)

Definition predicate_exists_eval {X Y : C} (k : Hom X Y) (q : Hom Y Ω)
  : ∃Ω[k] (q ∘ k) ⊢Ω q
  := snd (predicate_exists_universal k (q ∘ k) q)
      (predicate_le_refl (q ∘ k)).

(** Monotonicity follows from the same left adjunction; no separate
    compatibility field is imposed on the chosen images. *)

(** 单调性由同一左伴随导出，不对选定像另加相容性字段。 *)

Definition predicate_exists_mono {X Y : C} (k : Hom X Y)
    {f g : Hom X Ω} (H : f ⊢Ω g)
  : ∃Ω[k] f ⊢Ω ∃Ω[k] g
  := snd (predicate_exists_universal k f (∃Ω[k] g))
      (predicate_le_trans H (predicate_exists_intro k g)).

(** Equal base arrows and predicates give equal existential predicates
    in specified hom equality, without identifying selected image objects. *)

(** 按指定 Hom 相等，相等基底箭头及谓词给出相等存在谓词，
    不识别选定像对象。 *)

Global Instance exists_predicate_proper {X Y : C}
  : Proper (≈[X, Y] ==> ≈[X, Ω] ==> ≈[Y, Ω]) exists_predicate.
Proof.
  intros k k' Hk f f' Hf. apply (fst (predicate_le_eq _ _)). split.
  - apply (snd (predicate_exists_universal k f (∃Ω[k'] f'))).
    rewrite Hk.
    exact (predicate_le_trans (fst (classified_sub_congr Hf))
      (predicate_exists_intro k' f')).
  - apply (snd (predicate_exists_universal k' f' (∃Ω[k] f))).
    rewrite <- Hk.
    exact (predicate_le_trans (snd (classified_sub_congr Hf))
      (predicate_exists_intro k f)).
Qed.

(** Retain the exact monotonicity factors in the induced predicate functor. *)

(** 在诱导的谓词函子中保留同一单调性因子。 *)

Definition PredicateExistsF {X Y : C} (k : Hom X Y)
  : Fct (PredicateCat X) (PredicateCat Y)
  := @PreorderF _ _ _ _ (PredicatePreorder X) (PredicatePreorder Y)
      (exists_predicate k) (λ f g H, predicate_exists_mono k H).

(** Assemble the actual left adjunction using the general preorder bridge,
    with no new proof of its naturality or triangle laws. *)

(** 用一般预序桥梁组装实际左伴随，不另证其自然性或三角律。 *)

Definition PredicateExistsAdj {X Y : C} (k : Hom X Y)
  : PredicateExistsF k ⊣ PredicateReindexF k
  := PreorderAdj (PredicateExistsF k) (PredicateReindexF k)
      (predicate_exists_universal k).

(** Forward transposition is the retained universal-property map. *)

(** 正向转置就是保留的泛性质映射。 *)

Definition predicate_exists_adjunct_data {X Y : C} (k : Hom X Y)
    (f : Hom X Ω) (q : Hom Y Ω) (H : ∃Ω[k] f ⊢Ω q)
  : adjunct (PredicateExistsAdj k) H
    = fst (predicate_exists_universal k f q) H
  := eq_refl.

(** Reverse transposition is the retained image-minimality map. *)

(** 反向转置就是保留的像最小性映射。 *)

Definition predicate_exists_unadjunct_data {X Y : C} (k : Hom X Y)
    (f : Hom X Ω) (q : Hom Y Ω) (H : f ⊢Ω q ∘ k)
  : unadjunct (PredicateExistsAdj k) H
    = snd (predicate_exists_universal k f q) H
  := eq_refl.

(** The actual unit retains existential introduction. *)

(** 实际单位保留存在引入。 *)

Definition predicate_exists_unit_data {X Y : C} (k : Hom X Y)
    (f : Hom X Ω)
  : adj_unit (PredicateExistsAdj k) f = predicate_exists_intro k f
  := eq_refl.

(** The actual counit retains existential evaluation. *)

(** 实际余单位保留存在求值。 *)

Definition predicate_exists_counit_data {X Y : C} (k : Hom X Y)
    (q : Hom Y Ω)
  : adj_counit (PredicateExistsAdj k) q = predicate_exists_eval k q
  := eq_refl.

(** Frobenius moves a predicate independent of the quantified witness
    outside the existential. Derive the needed equalizers from the same
    products and pullbacks, then use substitution of Heyting implication. *)

(** Frobenius 律将不依赖量化见证的谓词移到存在量词之外。
    从同一积与拉回导出所需等化子，再使用 Heyting 蕴含的代入律。 *)

Theorem exists_predicate_frobenius {X Y : C} (k : Hom X Y)
    (f : Hom X Ω) (q : Hom Y Ω)
  : ∃Ω[k] (f ∧Ω (q ∘ k)) ≈ (∃Ω[k] f) ∧Ω q.
Proof.
  pose (EQ := @ProductPullbackEqualizer C HP PB).
  apply (fst (predicate_le_eq _ _)). split.
  - apply predicate_conjunction_pair.
    + exact (predicate_exists_mono k (predicate_conjunction_left f (q ∘ k))).
    + apply (snd (predicate_exists_universal k (f ∧Ω (q ∘ k)) q)).
      apply predicate_conjunction_right.
  - apply (snd (@predicate_implication_universal C HT HC PB HP EQ Y
      (∃Ω[k] f) q (∃Ω[k] (f ∧Ω (q ∘ k))))).
    apply (snd (predicate_exists_universal k f _)).
    rewrite implication_comp.
    apply (fst (@predicate_implication_universal C HT HC PB HP EQ X
      f (q ∘ k) ((∃Ω[k] (f ∧Ω (q ∘ k))) ∘ k))).
    apply predicate_exists_intro.
Qed.

End ExistentialQuantification.
