From Cats Require Export
  CHL.Simple.ProofCategory
  STLC.Model.
From Cats Require Import
  STLC.CCC
  STLC.TypeCategory
  STLC.ContextEquivalence
  Cat.CatCat
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.Equivalence.CCC.

#[local]
Open Scope stlc_ctx_scope.

(** * Cartesian Closed Structure on Certified Trees

    Decode a certified tree to a term and transport the
    chosen operations along the equivalence. Their object
    codes are the type constructors. *)

(** * 带证书推导树的笛卡尔闭结构

    将带证书的推导树解码为项，沿等价运输选定运算。
    对象编码即为类型构造子。 *)

Section Correspondence.
Universes b e l.
Context (V : Type@{b}).
Let T := TyCat_CCC V : CCC@{b b e l l}.
Let P := ProofCat V : Cat@{b b e l l}.
Let E : P ≅[CatCat] (T : Cat)
  := ProofCategoryEquivalence V.

(** Truth, conjunction and implication give the chosen objects. *)

(** 真、合取与蕴含给出选定的对象。 *)

Definition CertifiedCCC
  : CCC@{b b e l l}
  := EquivalenceCCC (iso_symm E).

(** Upgrade the same two translations to CCC functors. *)

(** 将原来的两个翻译提升为笛卡尔闭函子。 *)

Definition CurryHowardIso
  : CertifiedCCC ≅[CCCCat] T
  := EquivalenceCCCIso E.

End Correspondence.

(** The composite interprets each proof as a substitution
    between singleton contexts. Its inverse packs arbitrary
    contexts into product formulas before reading the proof. *)

(** 复合同构将证明解释为单变量上下文之间的代换。
    逆向先把任意上下文打包成积公式，再读回证明。 *)

Definition CurryHowardLambekIso@{b e l +} (B : Type@{b})
  : CertifiedCCC B ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := iso_trans (CurryHowardIso B) (HowardLambekIso B).
