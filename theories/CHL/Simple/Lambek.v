From Cats Require Export
  CHL.Simple.CurryHoward
  CHL.Simple.Presheaf.
From Cats Require Import
  STLC.CCC
  STLC.TypeCategory
  STLC.ContextEquivalence
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.Equivalence.CCC.

#[local]
Open Scope stlc_ctx_scope.

(** * Types and Contexts as Cartesian Closed Categories

    Singleton inclusion and packing are quasi-inverses.
    Lift them with the chosen syntax operations on both sides. *)

(** * 作为笛卡尔闭范畴的类型与上下文

    单变量嵌入与上下文打包互为拟逆。
    沿用两边选定的语法运算将这对函子提升为同构。 *)

Definition HowardLambekIso@{b e l +} (B : Type@{b})
  : (TyCat_CCC B : CCC@{b b e l l})
    ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := EquivalenceCCCIso (ContextCategoryEquivalence B).

(** The composite interprets each proof as a substitution
    between singleton contexts. Its inverse packs arbitrary
    contexts into product formulas before reading the proof. *)

(** 复合同构将证明解释为单变量上下文之间的代换。
    逆向先把任意上下文打包成积公式，再读回证明。 *)

Definition CurryHowardLambekIso@{b e l +} (B : Type@{b})
  : ProofCat_CCC B ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := iso_trans (CurryHowardIso B) (HowardLambekIso B).

(** ** Agreement on Single Premises

    The CCC functor and the presheaf isomorphism send a proof
    with one premise to the same substitution. Both compute
    by decoding its tree and assigning the result to the only
    variable of the target. *)

(** ** 单前提上的相容性

    笛卡尔闭函子和预层同构把单前提证明送到同一代换。
    二者都解码推导树，再将结果赋给目标中唯一的变量。 *)

Section Singleton.
Universes b e l.
Context {B : Type@{b}} {A U : Ty B}.
Let E : ProofCat_CCC B ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := CurryHowardLambekIso B.

Lemma singleton_coherence (p : SimpleProof (∅ ▻ A) U)
  : fmap E.1 (X := A) (Y := U) p
    ≈ (proof_representation_iso U).1 (∅ ▻ A) p.
Proof. reflexivity. Qed.

End Singleton.
