From Cats.Cat Require Export
  CCC.Model
  CCC.Category
  Comma.Structured
  Diagram.Discrete.
From Cats.Cat Require Import
  Core
  Functor.Core
  Natural
  Isomorphism
  CCC.Core
  CCC.Functor
  CatCat.

(** * Free Models and Discrete Universal Arrows

    The forgetful functor lands in categories with arrows
    compared by natural isomorphism. On a discrete source
    the comparison amounts to one isomorphism per generator. *)

(** * 自由模型与离散泛箭头

    遗忘函子的目标范畴以自然同构比较函子。
    当源离散时，比较只需每个生成元处的一个同构。 *)

Section FreeModels.
Context {B : Type} (M : CCCModel B).

Definition GenDiagram
  : Hom[CatCat] (DiscreteCat B) M
  := DiscreteF (gen M).

(** A model map induces the comparison triangle using
    exactly its chosen generator isomorphisms. *)

(** 模型映射用选定的生成元同构给出比较三角形。 *)

Definition gen_diagram_triangle {N : CCCModel B}
    (F : CCCModelMap M N)
  : DiscreteF (gen N) ≅N (F : Fct M N) ∘F GenDiagram.
Proof.
  exists (@FreeN (DiscreteGraph B) N (DiscreteF (gen N))
    (F ∘F GenDiagram)
    (λ b, (gen_iso F b).1) (λ x y e, match e with end)).
  exact (λ b, (gen_iso F b).2).
Defined.

(** Model initiality implies universal factorization.
    Uniqueness here forgets the chosen comparisons. *)

(** 模型始性推出泛分解。此处的唯一性忘掉选定比较。 *)

Definition initial_universal_diagram
    (h : @is_initial (CCCModelCat B) M)
  : is_universal_arrow CCCForgetF (A := M) GenDiagram.
Proof.
  intros C D.
  pose (N := MakeCCCModel C
    (Build_HasGenInterp B C (λ b, D b))).
  destruct (h N) as [F p].
  exists (F : CCCFct M N). split.
  - symmetry. transitivity (DiscreteF (gen N)).
    + symmetry. exact (discrete_fct_nat_iso D).
    + exact (gen_diagram_triangle F).
  - intros G q. symmetry in q.
    pose (G' := CCCModelMapOfIso (X := M) (Y := N) G
      (λ b, (q.1 b; q.2 b))).
    exact (that p G' I).1.
Defined.

End FreeModels.

(** The functor drops the compatibility equation from
    equality of model maps. Retain the comparison itself
    in the commuting triangle of a structured arrow. *)

(** 函子在比较模型映射时忘掉相容方程。
    比较本身保留在结构箭头的交换三角形中。 *)

Definition GenStructuredOb {B} (M : CCCModel B)
  : ((DiscreteCat B) ↓[CCCForgetF])
  := StructuredOb CCCForgetF (A := M) (GenDiagram M).

#[program]
Definition GenDiagramF (B : Type)
  : Fct (CCCModelCat B) ((DiscreteCat B) ↓[CCCForgetF])
  := MakeFct
    {|fobj := GenStructuredOb
    ; fmap M N F := StructuredMap CCCForgetF
        (GenStructuredOb M) (GenStructuredOb N)
        (F : CCCFct M N)
        (symmetry (gen_diagram_triangle M F))
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros F G h. split; [exact tt | exact h.1]. Defined.
Next Obligation. split; [exact tt | reflexivity]. Defined.
Next Obligation. split; [exact tt | reflexivity]. Defined.

Definition GenDiagramF_initial {B : Type} {M : CCCModel B}
    (h : @is_initial (CCCModelCat B) M)
  : @is_initial ((DiscreteCat B) ↓[CCCForgetF]) (GenDiagramF B M)
  := universal_arrow_is_initial _ (initial_universal_diagram M h).
