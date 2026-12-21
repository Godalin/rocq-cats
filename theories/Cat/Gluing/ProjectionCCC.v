From Cats Require Export
  Cat.Gluing.CCC.
From Cats Require Import
  Cat.Core
  Cat.Pullback
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Functor
  Cat.Isomorphism.

(** * The Cartesian Closed Base Projection

    Gluing exponentials have the selected base exponential as their base.
    Their base evaluation is the original evaluation. Consequently the
    right projection preserves exponentials, independently of the chosen
    left pullback vertices. No closure of a relation subclass follows. *)

(** * 笛卡尔闭基投影

    粘合指数以选定基指数为基，其基求值就是原求值。因此右投影保持指数，
    与选定的左侧拉回顶点无关；这不推出关系子类的封闭性。 *)

(** ** Explicit Source Choices

    Fix the base CCC, the left products/exponentials, product preservation
    and only the comparison pullbacks used in the Gluing CCC. *)

(** ** 显式来源选择

    固定基 CCC、左侧积与指数、积保持性以及粘合 CCC 使用的比较拉回。 *)

Section ClosedProjection.
Context (C : CCC) {D : Cat} (F : Fct C D).
Context `{PD : !HasProduct D} `{ED : !HasExponential PD}.
Context (preserves : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D,
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y)
        (gluing_exp_base F preserves X Y) E p q).
Let GC := Gluing_CCC F preserves pullbacks.

(** The inverse base product comparison is the original pairing of its
    projections, hence identity in specified Hom equality. *)

(** 基逆积比较就是原有投影配对，因此按指定 Hom 相等为恒等。 *)

Lemma gluing_right_product_inv (X Y : Gluing F)
  : preserved_product_inv (GluingRightF F)
      (gluing_right_product F preserves) X Y ≈ id.
Proof. exact product_pair_η. Qed.

(** The canonical exponential comparison is identity in Hom equality,
    regardless of the selected left pullback or its law witnesses. *)

(** 规范指数比较按 Hom 相等为恒等，与所选左拉回及其定律见证无关。 *)

Lemma gluing_right_exp_cmp (X Y : Gluing F)
  : @exp_cmp GC C (GluingRightF F)
      (CartCat_hasProduct GC) (CCC_hasExponential GC)
        (CartCat_hasProduct C) (CCC_hasExponential C)
      (gluing_right_product F preserves) X Y ≈ id.
Proof.
  change (@Cats.Cat.Exponential.Core.curry C
    (CartCat_hasProduct C) (CCC_hasExponential C)
    (comma_right_ob X) (comma_right_ob Y)
    (comma_right_ob Y ^ comma_right_ob X)%ob
    (@eval C (CartCat_hasProduct C) (CCC_hasExponential C)
      (comma_right_ob X) (comma_right_ob Y) ∘
      preserved_product_inv (GluingRightF F) (gluing_right_product F preserves)
        (@exp GC (CartCat_hasProduct GC)
          (CCC_hasExponential GC) Y X) X) ≈ id).
  rewrite gluing_right_product_inv.
  transitivity (@Cats.Cat.Exponential.Core.curry C
    (CartCat_hasProduct C)
    (CCC_hasExponential C) (comma_right_ob X) (comma_right_ob Y)
    (comma_right_ob Y ^ comma_right_ob X)%ob eval).
  - apply exp_curry_proper. exact (@comp_id_r C _ _ _).
  - apply exp_curry_eval.
Qed.

(** Explicitly package the existing finite-product witness and the
    identity inverse for the exponential comparison. *)

(** 显式打包已有有限积见证及指数比较的恒等逆。 *)

Program Definition GluingRight_IsCCCF : @IsCCCF GC C (GluingRightF F)
  :=
  let cart := GluingRight_IsCartF F preserves in
  {|IsCCCF_preservesTerminal := IsCartF_preservesTerminal cart
  ; IsCCCF_preservesProduct := IsCartF_preservesProduct cart
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  exact (is_iso_equiv (symmetry (gluing_right_exp_cmp X Y)) (@iso_refl C _).2).
Defined.

(** The complete functor retains the original projection action. *)

(** 完整函子保留原投影作用。 *)

Definition GluingRightCCCF : CCCFct GC C
  := @CCCFctOfIsCCCF GC C (GluingRightF F) GluingRight_IsCCCF.

End ClosedProjection.
