From Cats Require Export
  Cat.Profunctor.Promonad.Coend
  Cat.Profunctor.Promonad.RoundTrip
  Cat.Profunctor.Hom
  Cat.Profunctor.LeftUnit
  Cat.Profunctor.RightUnit.
From Cats Require Import
  Cat.Core
  Cat.Profunctor.Compose.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Pure Units for Coend Multiplication

    Factor the original pure functor's Hom map through the accepted
    lowering comparison. Its naturality is inherited; the original unit
    equations imply the two complete coend unit diagrams. The actual base
    Hom carrier and equality levels must fit the Hom unit's value bounds. *)

(** * Coend 乘法的纯单位

    将原纯函子的 Hom 映射经已验收的降低比较分解。自然性由原理论继承，
    原单位方程导出两个完整 coend 单位图。实际基 Hom 载体及相等层级须容纳于
    Hom 单位的值界内。 *)

Section Unit.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P).

(** This map keeps exactly the supplied pure lift of the original arrow. *)

(** 此映射恰好保留原箭头的给定纯提升。 *)

Definition PromonadUnitN : (HomProf C) ⇒ P
  := PromonadReturnLowerN P H ∘Nv HomProfMapN (PromonadPureF P H).

(** The unit component computes without using its naturality witness. *)

(** 单位分量计算不使用其自然性见证。 *)

Lemma promonad_unit_value {X Y : C} (f : Hom X Y)
  : PromonadUnitN (X,Y) (Lift f) ≈S pureᵖ[H; f].
Proof. reflexivity. Qed.

End Unit.

(** ** The Two Coend Unit Diagrams

    Fix the self-composition and each indicated Hom composition separately.
    Generator extensionality compares the original unit evaluations with
    multiplication after pure insertion; no other composite is chosen. *)

(** ** 两个 Coend 单位图

    分别固定自复合及所指 Hom 复合。生成元外延性将原单位求值与纯插入后乘法
    比较，不选择其他复合。 *)

Section UnitDiagrams.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) `{HC : !HasProfComp C C C P P}.
Let e := PromonadUnitN P H.
Let m := PromonadCompN P H.

(** The output pure step is the original left coend evaluation. *)

(** 纯输出步骤是原左 coend 求值。 *)

Lemma promonad_coend_unit_l
    `{HL : !HasProfComp C C C (HomProf C) P}
  : (m ∘Nv ProfCompMapN e IdN) ≈N ProfLeftUnitorN P.
Proof.
  intros [X Z].
  change ((m (X,Z) ∘r ProfCompMapN e IdN (X,Z)) ≈f
    ProfLeftUnitorN P (X,Z)).
  apply (@prof_comp_hom_ext C C C (HomProf C) P X Z
    (@hasProfCompCoend C C C (HomProf C) P HL X Z) (P (X,Z))).
  intros Y [x [f]].
  change (promonad_coend_mul P H
    (ProfCompMapN e IdN (X,Z) (ιPr[HomProf C; P; Y] (x,Lift f))) ≈S
    prof_left_unit_out P X Z (ιPr[HomProf C; P; Y] (x,Lift f))).
  rewrite (@prof_comp_map_inject C C C (HomProf C) P P P HL HC
    e IdN X Y Z x (Lift f)).
  change (promonad_coend_mul P H (ιPr[P; P; Y] (x,pureᵖ[H; f])) ≈S
    prof_left_unit_out P X Z (ιPr[HomProf C; P; Y] (x,Lift f))).
  rewrite promonad_coend_mul_β, prof_left_unit_β.
  exact (promonad_unit_r (isPromonadOps H) x f).
Qed.

(** The input pure step is the original opposite-derived right evaluation. *)

(** 纯输入步骤是由反范畴导出的原右求值。 *)

Lemma promonad_coend_unit_r
    `{HR : !HasProfComp C C C P (HomProf C)}
  : (m ∘Nv ProfCompMapN IdN e) ≈N ProfRightUnitorN P.
Proof.
  intros [X Z].
  change ((m (X,Z) ∘r ProfCompMapN IdN e (X,Z)) ≈f
    ProfRightUnitorN P (X,Z)).
  apply (@prof_comp_hom_ext C C C P (HomProf C) X Z
    (@hasProfCompCoend C C C P (HomProf C) HR X Z) (P (X,Z))).
  intros Y [[f] x].
  change (promonad_coend_mul P H
    (ProfCompMapN IdN e (X,Z) (ιPr[P; HomProf C; Y] (Lift f,x))) ≈S
    prof_right_unit_out P X Z (ιPr[P; HomProf C; Y] (Lift f,x))).
  rewrite (@prof_comp_map_inject C C C P P (HomProf C) P HR HC
    IdN e X Y Z (Lift f) x).
  change (promonad_coend_mul P H (ιPr[P; P; Y] (pureᵖ[H; f],x)) ≈S
    prof_right_unit_out P X Z (ιPr[P; HomProf C; Y] (Lift f,x))).
  rewrite promonad_coend_mul_β.
  rewrite (@prof_right_unit_β C C P X Z
    (@hasProfCompCoend C C C P (HomProf C) HR X Z) Y f x).
  exact (promonad_unit_l (isPromonadOps H) f x).
Qed.

End UnitDiagrams.

(** ** Strength of the Unit

    Fix the supplied compatible strength. Pure preservation gives the
    square from the original Hom strength, without a coend premise. *)

(** ** 单位的强度

    固定给定相容强度。纯保持性给出从原 Hom 强度出发的方块，无需 coend 前提。 *)

Section Strength.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) (SP : HasProfStrength (MC := MC) P).
Context (HS : IsPromonadStrength MC H SP).

(** The original pure-strength equation supplies the whole preservation law. *)

(** 原纯强度方程提供完整保持律。 *)

Lemma promonad_unit_strength
  : is_prof_strength_hom (SP := HomProfStrength MC) (SQ := SP) (PromonadUnitN P H).
Proof.
  intros Z X Y f.
  change (pureᵖ[H; Z ⊲ lower f] ≈S (prof_strength (S := SP) Z) pureᵖ[H; lower f]).
  symmetry. exact (promonad_strength_pure HS Z (lower f)).
Qed.

End Strength.
