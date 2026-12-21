From Cats Require Export
  Cat.Profunctor.StrongCompose
  Cat.Profunctor.Hom
  Cat.Profunctor.LeftUnit
  Cat.Profunctor.RightUnit.
From Cats Require Import
  Instance.Set.Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Strong Hom Unit Comparisons

    The existing Hom unitors commute with the chosen context action.
    Their original evaluation and identity-insertion maps therefore give
    isomorphisms of strong profunctors. No symmetry, tensor preservation
    of coends or new choice of a composition model is needed. *)

(** * 强 Hom 单位比较

    已有 Hom 单位子与选定上下文作用交换，因此原求值及恒等插入映射给出强
    profunctor 的同构。不需要对称性、张量保持 coend 或新的复合模型选择。 *)

(** ** Evaluation at Fixed Boundaries

    Fix one strength on a profunctor and one context. Each square uses
    only its source and target kernel coends. The Hom carrier and equality
    levels must fit independently in the value bounds; the base object
    level is unrestricted. *)

(** ** 固定边界上的求值

    固定 profunctor 的一个强度及一个上下文。每个方块只使用来源和目标的核
    coend。Hom 载体及相等层级须分别容纳于值界中，基范畴对象层级不受限制。 *)

Section FixedBoundaries.
Universes o h e s u p.
Context {C : Cat@{o h e s s}} (MC : HasMonoidal C).
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (SP : HasProfStrength (MC := MC) P).
Context (Z X Y : C).

(** Left evaluation commutes with context by the output naturality of
    the supplied strength. Generator extensionality gives the full square. *)

(** 左求值由给定强度的输出自然性与上下文交换；生成元外延性给出完整方块。 *)

Lemma prof_left_unit_strength
    `{HS : !HasCoend SetCat (ProfCompKernel (HomProf C) P X Y)}
    `{HT : !HasCoend SetCat
      (ProfCompKernel (HomProf C) P (Z ⊗ X) (Z ⊗ Y))}
  : (prof_left_unit_out P (Z ⊗ X) (Z ⊗ Y) ∘r
      @prof_comp_strength C MC (HomProf C) P
        (HomProfStrength MC) SP Z X Y HT HS) ≈f
      ((prof_strength (S := SP) Z) ∘r prof_left_unit_out P X Y).
Proof.
  apply (@prof_comp_hom_ext C C C (HomProf C) P X Y HS).
  intros B [x [f]].
  change (prof_left_unit_out P (Z ⊗ X) (Z ⊗ Y)
    (prof_comp_strength MC (HomProf C) P (SQ := HomProfStrength MC) (SP := SP) Z X Y
      (ιPr[HomProf C; P; B] (x,{|lower := f|}))) ≈S
    (prof_strength (S := SP) Z) (prof_left_unit_out P X Y
      (ιPr[HomProf C; P; B] (x,{|lower := f|})))).
  transitivity (prof_left_unit_out P (Z ⊗ X) (Z ⊗ Y)
    (ιPr[HomProf C; P; Z ⊗ B]
      ((prof_strength (S := SP) Z) x,(prof_strength (S := HomProfStrength MC) Z) {|lower := f|}))).
  - apply func_proper. apply prof_comp_strength_inject.
  - transitivity (rmap[P; Z ⊲ f] ((prof_strength (S := SP) Z) x)).
    + apply prof_left_unit_β.
    + transitivity ((prof_strength (S := SP) Z) (rmap[P; f] x)).
      * symmetry. exact (prof_strength_rmap (S := SP) Z f x).
      * apply func_proper. symmetry. apply prof_left_unit_β.
Qed.

(** Right evaluation is the corresponding input-naturality square.
    The underlying right unitor still comes from opposite co-Yoneda. *)

(** 右求值是对应的输入自然性方块；底层右单位子仍来自反 co-Yoneda。 *)

Lemma prof_right_unit_strength
    `{HS : !HasCoend SetCat (ProfCompKernel P (HomProf C) X Y)}
    `{HT : !HasCoend SetCat
      (ProfCompKernel P (HomProf C) (Z ⊗ X) (Z ⊗ Y))}
  : (prof_right_unit_out P (Z ⊗ X) (Z ⊗ Y) ∘r
      @prof_comp_strength C MC P (HomProf C)
        SP (HomProfStrength MC) Z X Y HT HS) ≈f
      ((prof_strength (S := SP) Z) ∘r prof_right_unit_out P X Y).
Proof.
  apply (@prof_comp_hom_ext C C C P (HomProf C) X Y HS).
  intros B [[f] x].
  change (prof_right_unit_out P (Z ⊗ X) (Z ⊗ Y)
    (prof_comp_strength MC P (HomProf C) (SQ := SP) (SP := HomProfStrength MC) Z X Y
      (ιPr[P; HomProf C; B] ({|lower := f|},x))) ≈S
    (prof_strength (S := SP) Z) (prof_right_unit_out P X Y
      (ιPr[P; HomProf C; B] ({|lower := f|},x)))).
  transitivity (prof_right_unit_out P (Z ⊗ X) (Z ⊗ Y)
    (ιPr[P; HomProf C; Z ⊗ B]
      ((prof_strength (S := HomProfStrength MC) Z) {|lower := f|},(prof_strength (S := SP) Z) x))).
  - apply func_proper. apply prof_comp_strength_inject.
  - transitivity (lmap[P; Z ⊲ f] ((prof_strength (S := SP) Z) x)).
    + exact (prof_right_unit_β P (Z ⊗ X) (Z ⊗ Y)
        (Z ⊗ B) (Z ⊲ f) ((prof_strength (S := SP) Z) x)).
    + transitivity ((prof_strength (S := SP) Z) (lmap[P; f] x)).
      * symmetry. exact (prof_strength_lmap (S := SP) Z f x).
      * apply func_proper. symmetry.
        exact (prof_right_unit_β P X Y B f x).
Qed.

End FixedBoundaries.

(** ** Preservation for Supplied Composition Families

    A chosen family packages each fixed square as strength preservation
    of the original natural unitor. Its specified inverse preserves
    strength by the general inverse-square theorem, without another
    generator proof or an equality of inverse witnesses. *)

(** ** 给定复合族的保持性

    选定族将固定方块打包为原自然单位子的强度保持性。其指定逆由一般逆方块
    定理保持强度，不再证明生成元方程，也不要求逆见证相等。 *)

Section Preservation.
Universes o h e s u p.
Context {C : Cat@{o h e s s}} (MC : HasMonoidal C).
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (SP : HasProfStrength (MC := MC) P).

(** The original left natural unitor preserves the selected strength. *)

(** 原左自然单位子保持选定强度。 *)

Lemma prof_left_unitor_strength_hom
    `{HC : !HasProfComp C C C (HomProf C) P}
  : is_prof_strength_hom
      (SP := ProfCompStrength MC (HomProf C) P (SQ := HomProfStrength MC) (SP := SP))
      (SQ := SP)
      (ProfLeftUnitorN P).
Proof. intros Z X Y. exact (prof_left_unit_strength MC P SP Z X Y). Qed.

(** The same identity-insertion inverse preserves strength. *)

(** 同一恒等插入逆保持强度。 *)

Lemma prof_left_unitor_inv_strength_hom
    `{HC : !HasProfComp C C C (HomProf C) P}
  : is_prof_strength_hom
      (SP := SP)
      (SQ := ProfCompStrength MC (HomProf C) P (SQ := HomProfStrength MC) (SP := SP))
      (ProfLeftUnitorInvN P).
Proof.
  exact (prof_strength_hom_inverse (ProfLeftUnitorN P)
    prof_left_unitor_strength_hom (ProfLeftUnitor P).2).
Qed.

(** The original right natural unitor preserves the selected strength. *)

(** 原右自然单位子保持选定强度。 *)

Lemma prof_right_unitor_strength_hom
    `{HC : !HasProfComp C C C P (HomProf C)}
  : is_prof_strength_hom
      (SP := ProfCompStrength MC P (HomProf C) (SQ := SP) (SP := HomProfStrength MC))
      (SQ := SP)
      (ProfRightUnitorN P).
Proof. intros Z X Y. exact (prof_right_unit_strength MC P SP Z X Y). Qed.

(** The right identity-insertion inverse uses the same general theorem. *)

(** 右恒等插入逆使用同一个一般定理。 *)

Lemma prof_right_unitor_inv_strength_hom
    `{HC : !HasProfComp C C C P (HomProf C)}
  : is_prof_strength_hom
      (SP := SP)
      (SQ := ProfCompStrength MC P (HomProf C) (SQ := SP) (SP := HomProfStrength MC))
      (ProfRightUnitorInvN P).
Proof.
  exact (prof_strength_hom_inverse (ProfRightUnitorN P)
    prof_right_unitor_strength_hom (ProfRightUnitor P).2).
Qed.

End Preservation.

(** ** Isomorphisms in the Strong Profunctor Category

    Bundle the existing Hom strength and lift the original specified
    unit comparisons. Each construction uses the supplied composition
    family and the strength stored in its strong profunctor, exactly once. *)

(** ** 强 Profunctor 范畴中的同构

    打包已有 Hom 强度，并提升原指定单位比较。每个构造使用给定复合族及强
    profunctor 中唯一存储的强度。 *)

Section StrongComparisons.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).

(** Hom with its original tensor-context strength; no global selection. *)

(** 带原张量上下文强度的 Hom，不作全局选择。 *)

Definition StrongHomProf
  : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC
  := MakeStrongProf (HomProf C) (HomProfStrength MC).

(** Lift the original left unitor and retain its same specified inverse. *)

(** 提升原左单位子，保留同一指定逆。 *)

Definition StrongProfLeftUnitor
    (P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC)
    `{HC : !HasProfComp C C C StrongHomProf P}
  : StrongProfComp MC StrongHomProf P ≅[@StrongProfCat _ MC] P
  := StrongProfIso (MC := MC) (StrongProfComp MC StrongHomProf P) P
      (ProfLeftUnitorN P;
        prof_left_unitor_strength_hom MC P
          (StrongProf_hasProfStrength P))
      (ProfLeftUnitor P).2.

(** Lift the original right unitor using that profunctor's stored strength. *)

(** 用该 profunctor 存储的强度提升原右单位子。 *)

Definition StrongProfRightUnitor
    (P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC)
    `{HC : !HasProfComp C C C P StrongHomProf}
  : StrongProfComp MC P StrongHomProf ≅[@StrongProfCat _ MC] P
  := StrongProfIso (MC := MC) (StrongProfComp MC P StrongHomProf) P
      (ProfRightUnitorN P;
        prof_right_unitor_strength_hom MC P
          (StrongProf_hasProfStrength P))
      (ProfRightUnitor P).2.

End StrongComparisons.
