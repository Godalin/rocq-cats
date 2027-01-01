From Cats Require Export
  Logic.IPC.CCC.Lindenbaum
  CHL.Simple.Independent
  STLC.Model.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal
  Cat.Isomorphism
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model.

(** * Comparing the Free Models

    The reflector preserves initial objects. This gives
    a second construction of a free model, starting with
    any of the three syntactic presentations. *)

(** * 比较自由模型

    反射函子保持始对象。由此可从三种语法呈现中的任意一种
    出发，得到自由模型的另一种构造。 *)

(** Fix the common universe bounds for the three presentations. *)

(** 固定三种呈现共用的宇宙界。 *)

Section Comparison.
Universes b e l.
Context (B : Type@{b}).
Let T := TyModel B : CCCModel@{b l b b e} B.
Let P := ProofModel B : CCCModel@{b l b b e} B.
Let C := CtxModel B : CCCModel@{b l b b e} B.
Let L := FragmentFormulaModel B.
Let ty_initial : @is_initial (CCCModelCat B) T := TyModel_initial B.
Let proof_initial : @is_initial (CCCModelCat B) P
  := ProofModel_initial B.
Let ctx_initial : @is_initial (CCCModelCat B) C
  := CtxModel_initial B.

Definition FreeImpMeetIso
  : ReachModel T ≅[ImpMeetModelCat B] L
  := free_model_comparison ty_initial.

Definition CtxLindenbaumIso
  : ReachModel C ≅[ImpMeetModelCat B] L
  := free_model_comparison ctx_initial.

(** The comparisons commute with any model map between
    these presentations, including [IPCTypeModelIso]
    and [HowardLambekModelIso] in the forward direction. *)

(** 比较与这些呈现间的任意模型映射交换，特别是两个 CHL 同构
    的正向翻译。 *)

Lemma FreeImpMeetIso_coherence (f : Hom[CCCModelCat B] P T)
  : FreeImpMeetIso.1 ∘ reach_map f
    ≈ (ProofFormulaIso B).1.
Proof.
  apply initial_arrow_eq.
  exact (ReachModel_initial proof_initial).
Qed.

Lemma CtxLindenbaumIso_coherence (f : Hom[CCCModelCat B] T C)
  : CtxLindenbaumIso.1 ∘ reach_map f
    ≈ FreeImpMeetIso.1.
Proof.
  apply initial_arrow_eq.
  exact (ReachModel_initial ty_initial).
Qed.

End Comparison.
