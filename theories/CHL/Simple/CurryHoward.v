From Cats.CHL.Simple Require Export ProofCategory.
From Cats.STLC Require Import TypeCategory.
From Cats.Cat Require Import
  Core
  CatCat
  CCC.Core
  CCC.Category
  Equivalence.CCC.

(** * Proofs and Types as Cartesian Closed Categories

    The two translations preserve the formula codes exactly.
    Transport the chosen CCC structure along their equivalence.
    The proof equations and cut were defined before this step. *)

(** * 作为笛卡尔闭范畴的证明与类型

    两个翻译原样保留公式编码。沿所得等价运输选定的笛卡尔闭结构。
    证明等式与切规则在运输之前已独立给出。 *)

Section Correspondence.
Universes b e l.
Context (V : Type@{b}).
Let T := TyCat_CCC V : CCC@{b b e l l}.
Let P := ProofCat V : Cat@{b b e l l}.
Let E : P ≅[CatCat] (T : Cat)
  := ProofCategoryEquivalence V.

(** Truth, conjunction and implication give the chosen objects. *)

(** 真、合取与蕴含给出选定的对象。 *)

Definition ProofCat_CCC
  : CCC@{b b e l l}
  := EquivalenceCCC (iso_symm E).

(** Upgrade the same two translations to CCC functors. *)

(** 将原来的两个翻译提升为笛卡尔闭函子。 *)

Definition CurryHowardIso
  : ProofCat_CCC ≅[CCCCat] T
  := EquivalenceCCCIso E.

End Correspondence.
