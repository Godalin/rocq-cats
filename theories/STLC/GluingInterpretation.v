From Cats Require Export
  Cat.Gluing.ProjectionCCC.
From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Pullback
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Functor
  STLC.Free.

(** * Projecting a Lifted Interpretation

    Choose base objects in the explicit Gluing CCC. The free interpretation
    lifts every type and term. Its base projection is canonically naturally
    isomorphic to the interpretation of the projected base objects. This
    supplies a generic categorical lifting step, not closure of a specified
    logical-relation subclass. No normalization theorem is used. *)

(** * 提升解释的投影

    在显式粘合 CCC 中选择基对象，自由解释即提升每个类型与项。其基投影与
    投影后的基对象解释规范地自然同构。这给出一般范畴提升步骤，而非指定
    逻辑关系子类的封闭性；不使用正规化定理。 *)

(** ** Supplied Gluing Structure and Base Assignment

    Keep all original product choices and comparison pullbacks. A base
    assignment includes each left carrier and its structure arrow. *)

(** ** 给定粘合结构与基赋值

    保留全部原积选择及比较拉回；基赋值包括每个左载体及其结构箭头。 *)

Section GluingInterpretation.
Context {B : Type} (C : CCC) {D : Cat} (F : Fct C D).
Context `{PD : !HasProduct D} `{ED : !HasExponential PD}.
Context (preserves : ∀ A U : C,
    is_product (F A) (F U) (F ((A × U)%ob)) (fmap F π1) (fmap F π2)).
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D,
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y)
        (gluing_exp_base F preserves X Y) E p q).
Let GC := Gluing_CCC F preserves pullbacks.
Context (I : B → Ob GC).
Let projection := GluingRightCCCF C F preserves pullbacks.

(** Project the lifted free interpretation using the explicit CCC functor. *)

(** 使用显式 CCC 函子投影提升后的自由解释。 *)

Definition ProjectedGluingInterpretF
  : Fct (TyCat B) C
  := projection ∘F (@TypeInterpretF B GC I).

(** Preservation composes using the existing comparison coherence. *)

(** 保持性通过已有比较相干律复合。 *)

Definition ProjectedGluingInterpret_IsCCCF
  : @IsCCCF (TyCat_CCC B) C ProjectedGluingInterpretF
  := @CompF_IsCCCF (TyCat_CCC B) GC C _ projection
      (@TypeInterpretF_IsCCCF B GC I) (CCCFctToIsCCCF projection).

(** The original interpretation comparison provides all type components
    and term naturality, retaining its selected inverses. *)

(** 原解释比较提供全部类型分量与项自然性，保留其选定逆。 *)

Definition gluing_interpretation_base_universal
  : ∃ α : (@TypeInterpretF B C (λ b, comma_right_ob (I b))) ≅N
      ProjectedGluingInterpretF,
      is_unique (R := NatEq)
        (λ η : (@TypeInterpretF B C (λ b, comma_right_ob (I b))) ⇒
          ProjectedGluingInterpretF, ∀ b, η (ty_base b) ≈ id) α.1
  := @type_interpretation_universal B C ProjectedGluingInterpretF
      ProjectedGluingInterpret_IsCCCF (λ b, comma_right_ob (I b))
      (λ b, iso_refl).

(** Retain the same canonical comparison and its inverse, together with
    the uniqueness certificate above rather than a new comparison proof. *)

(** 保留上述同一规范比较及其逆，以及其唯一性证书，不另证比较定理。 *)

Definition gluing_interpretation_base_iso
  : (@TypeInterpretF B C (λ b, comma_right_ob (I b))) ≅N
      ProjectedGluingInterpretF
  := gluing_interpretation_base_universal.1.

(** Transport the stored structure arrows to the canonical base
    interpretation. Naturality is the categorical preservation statement
    for every syntactic arrow, without a new induction on terms. *)

(** 将所存结构箭头运输到规范基解释。自然性就是对每个语法箭头的范畴保持
    陈述，不另作项归纳。 *)

Let comparison_inverse := InvN gluing_interpretation_base_iso.1
    gluing_interpretation_base_iso.2.

Program Definition GluingInterpretationN
  : (GluingLeftF F ∘F (@TypeInterpretF B GC I)) ⇒
      (F ∘F (@TypeInterpretF B C (λ b, comma_right_ob (I b))))
  := MakeNat
    {|nt A := fmap F (comparison_inverse A) ∘
      comma_arrow (@TypeInterpretF B GC I A)
    |}
    {|nat_naturality := _|}.
Next Obligation.
  change ((fmap F (comparison_inverse Y) ∘
    comma_arrow (@TypeInterpretF B GC I Y)) ∘
    comma_left (fmap (@TypeInterpretF B GC I) f) ≈
    fmap F (fmap (@TypeInterpretF B C (λ b, comma_right_ob (I b))) f) ∘
    (fmap F (comparison_inverse X) ∘ comma_arrow (@TypeInterpretF B GC I X))).
  pose proof (comma_comm (fmap (@TypeInterpretF B GC I) f)) as square.
  change (fmap F (comma_right (fmap (@TypeInterpretF B GC I) f)) ∘
    comma_arrow (@TypeInterpretF B GC I X) ≈
    comma_arrow (@TypeInterpretF B GC I Y) ∘
    comma_left (fmap (@TypeInterpretF B GC I) f)) in square.
  transitivity (fmap F (comparison_inverse Y) ∘
    (fmap F (comma_right (fmap (@TypeInterpretF B GC I) f)) ∘
      comma_arrow (@TypeInterpretF B GC I X))).
  - transitivity (fmap F (comparison_inverse Y) ∘
      (comma_arrow (@TypeInterpretF B GC I Y) ∘
        comma_left (fmap (@TypeInterpretF B GC I) f))).
    + apply comp_assoc.
    + apply comp_proper; [reflexivity | symmetry; exact square].
  - transitivity (fmap F (comparison_inverse Y ∘
      comma_right (fmap (@TypeInterpretF B GC I) f)) ∘
      comma_arrow (@TypeInterpretF B GC I X)).
    + rewrite (fmap_comp (IsFct := isFct F)). symmetry. apply comp_assoc.
    + transitivity (fmap F
        (fmap (@TypeInterpretF B C (λ b, comma_right_ob (I b))) f ∘
          comparison_inverse X) ∘ comma_arrow (@TypeInterpretF B GC I X)).
      * apply comp_proper; [| reflexivity].
        apply (fmap_proper (IsFct := isFct F)).
        exact (nat_naturality comparison_inverse f).
      * rewrite (fmap_comp (IsFct := isFct F)). apply comp_assoc.
Qed.

(** At a base type the comparison recovers precisely the supplied
    structure arrow, in the specified equality of the ambient category. *)

(** 在基类型处，比较按环境范畴的指定相等恢复给定结构箭头。 *)

Lemma gluing_interpretation_base (b : B)
  : GluingInterpretationN (ty_base b) ≈ comma_arrow (I b).
Proof.
  change (fmap F id ∘ comma_arrow (I b) ≈ comma_arrow (I b)).
  rewrite (fmap_id (IsFct := isFct F)), comp_id_l. reflexivity.
Qed.

End GluingInterpretation.
