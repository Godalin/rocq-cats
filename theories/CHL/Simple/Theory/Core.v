From Cats Require Export
  Cat.CCC.Presentation.Language
  Cat.CCC.Presentation.Deduction.
From Cats Require Import
  Cat.CatCat
  Cat.Induced
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category.

(** * Comparing Deductive Systems and Lambda Theories

    Transfer a translation by reading back in its source and
    compiling in its target. The reverse transport compiles
    first, then reads back. *)

(** * 比较演绎系统与演算理论

    在源处读回，再在目标处编译，由此搬运翻译。
    反向搬运先编译，再读回。 *)

Definition TheoryCurryHowardIso@{b h e l +}
  : WeakDeductiveSystemCat ≅[CatCat] WeakLambdaTheoryCat
  := @InducedChangeIso CCCCat@{_ l e l b h e l _ _ e}
    DeductiveSystem@{h b e} LambdaTheory@{h b e}
    DeductionCCC ExprCCC LambdaOf DeductionOf
    DeductionLambdaCCCIso (λ T, iso_symm (LambdaDeductionCCCIso T)).

Definition TheoryCHLIso@{b h e l +}
  : WeakDeductiveSystemCat ≅[CatCat] CCCCat@{_ l e l b h e l _ _ e}
  := iso_trans TheoryCurryHowardIso TheoryLanguageIso.

(** The induced action on a primitive deduction computes
    by applying the original translation to the rule. *)

(** 原始推导上的作用，直接按原翻译对这条规则的作用计算。 *)

Lemma theory_translation_rule {D E : DeductiveSystem}
    (F : Hom[WeakDeductiveSystemCat] D E) {X Y : Ty D}
    (c : @primitive D _ X Y)
  : fmap (fmap TheoryCurryHowardIso.1 F) (e_prim c)
    ≈ proof_expr (fmap F (d_rule c)).
Proof. reflexivity. Qed.
