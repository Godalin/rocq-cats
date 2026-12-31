From Cats Require Export
  Cat.CCC.Presentation.Language
  CHL.Theory.Deduction.
From Cats Require Import
  Cat.CatCat
  Cat.Induced
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category.

(** * Translations between Entire Theories

    A weak translation of deductive systems acts on formulas
    and derivations, respects proof equations and cut, and
    preserves the three connectives up to the canonical CCC
    comparisons. Parallel translations are compared by natural
    isomorphism, as in [WeakLambdaTheoryCat]. *)

(** * 理论之间的翻译

    演绎系统的弱翻译作用于公式和推导，保持证明等式与切，
    并在规范的笛卡尔闭比较同构下保持三个联结词。
    如同 [WeakLambdaTheoryCat]，平行翻译按自然同构比较。 *)

Definition WeakDeductiveSystemCat@{b h e l +}
  : Cat
  := @InducedCat CCCCat@{_ l e l b h e l _ _ e}
    DeductiveSystem@{h b e} DeductionCCC.

(** Transfer a translation by reading back in its source and
    compiling in its target. The reverse transport compiles
    first, then reads back. *)

(** 在源处读回，再在目标处编译，由此搬运翻译。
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
