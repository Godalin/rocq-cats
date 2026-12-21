From Cats Require Export
  Cat.Profunctor.StrongCompose
  Cat.Profunctor.Associator.
From Cats Require Import
  Instance.Set.Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Strong Reassociation of Profunctor Composition

    Reassociation and context extension preserve the same ordered triple
    of values. Reuse the original double-generator extensionality to prove
    their square, then lift the original specified natural isomorphism.
    Neither tensor preservation of coends nor symmetry is required. *)

(** * Profunctor 复合的强重结合

    重结合与上下文扩展保留同一有序三元值。复用原双重生成元外延性证明方块，
    再提升原指定自然同构；不要求张量保持 coend 或对称性。 *)

(** ** Context on Left-Associated Generators

    Choose only the first inner composition family and the source and
    target outer coends at one context and boundary. Two applications of
    the original strength generating equation keep all supplied choices. *)

(** ** 左结合生成元上的上下文

    只选择第一个内层复合族，以及一个上下文和边界处的来源、目标外层 coend。
    两次应用原强度生成元方程，保留全部给定选择。 *)

Section LeftGenerators.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (R Q P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (SR : HasProfStrength (MC := MC) R) (SQ : HasProfStrength (MC := MC) Q)
  (SP : HasProfStrength (MC := MC) P).
Context `{HI : !HasProfComp C C C Q P}.
Context (K X W : C).
Context `{HS : !HasCoend SetCat (ProfCompKernel R (Q ∘Pr P) X W)}.
Context `{HT : !HasCoend SetCat
  (ProfCompKernel R (Q ∘Pr P) (K ⊗ X) (K ⊗ W))}.

(** Both context-extended middle indices retain the original value order. *)

(** 两个扩展上下文后的中间指标保留原值顺序。 *)

Lemma prof_triple_left_strength_inject (Y B : C)
    (x : P (X,Y)) (y : Q (Y,B)) (z : R (B,W))
  : @prof_comp_strength C MC R (Q ∘Pr P) SR
      (ProfCompStrength MC Q P (SQ := SQ) (SP := SP)) K X W HT HS
      (ιcoend[ProfCompKernel R (Q ∘Pr P) X W] B
        (ιPr[Q; P; Y] (x,y),z)) ≈S
      ιcoend[ProfCompKernel R (Q ∘Pr P) (K ⊗ X) (K ⊗ W)] (K ⊗ B)
        (ιPr[Q; P; K ⊗ Y] ((prof_strength (S := SP) K) x,(prof_strength (S := SQ) K) y),
          (prof_strength (S := SR) K) z).
Proof.
  transitivity
    (ιcoend[ProfCompKernel R (Q ∘Pr P) (K ⊗ X) (K ⊗ W)] (K ⊗ B)
      ((prof_strength (S := ProfCompStrength MC Q P (SQ := SQ) (SP := SP)) K)
        (ιPr[Q; P; Y] (x,y)),(prof_strength (S := SR) K) z)).
  - exact (prof_comp_strength_inject MC R (Q ∘Pr P)
      (SQ := SR) (SP := ProfCompStrength MC Q P (SQ := SQ) (SP := SP))
      K X W B (ιPr[Q; P; Y] (x,y)) z).
  - apply func_proper. split; [| reflexivity].
    exact (prof_comp_strength_inject MC Q P (SQ := SQ) (SP := SP) K X B Y x y).
Qed.

End LeftGenerators.

(** ** Context on Right-Associated Generators

    Choose the last inner composition family and the two relevant outer
    coends. The same strength generating equation treats the other order
    of descent, without changing the mathematical value order. *)

(** ** 右结合生成元上的上下文

    选择最后一个内层复合族及两个相关外层 coend。相同的强度生成元方程处理
    另一种下降顺序，不改变数学上的值顺序。 *)

Section RightGenerators.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (R Q P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (SR : HasProfStrength (MC := MC) R) (SQ : HasProfStrength (MC := MC) Q)
  (SP : HasProfStrength (MC := MC) P).
Context `{HI : !HasProfComp C C C R Q}.
Context (K X W : C).
Context `{HS : !HasCoend SetCat (ProfCompKernel (R ∘Pr Q) P X W)}.
Context `{HT : !HasCoend SetCat
  (ProfCompKernel (R ∘Pr Q) P (K ⊗ X) (K ⊗ W))}.

(** Strength acts separately on all three values in the original order. *)

(** 强度按原顺序分别作用于全部三个值。 *)

Lemma prof_triple_right_strength_inject (Y B : C)
    (x : P (X,Y)) (y : Q (Y,B)) (z : R (B,W))
  : @prof_comp_strength C MC (R ∘Pr Q) P
      (ProfCompStrength MC R Q (SQ := SR) (SP := SQ)) SP K X W HT HS
      (ιcoend[ProfCompKernel (R ∘Pr Q) P X W] Y
        (x,ιPr[R; Q; B] (y,z))) ≈S
      ιcoend[ProfCompKernel (R ∘Pr Q) P (K ⊗ X) (K ⊗ W)] (K ⊗ Y)
        ((prof_strength (S := SP) K) x,
          ιPr[R; Q; K ⊗ B] ((prof_strength (S := SQ) K) y,(prof_strength (S := SR) K) z)).
Proof.
  transitivity
    (ιcoend[ProfCompKernel (R ∘Pr Q) P (K ⊗ X) (K ⊗ W)] (K ⊗ Y)
      ((prof_strength (S := SP) K) x,
        (prof_strength (S := ProfCompStrength MC R Q (SQ := SR) (SP := SQ)) K)
          (ιPr[R; Q; B] (y,z)))).
  - exact (prof_comp_strength_inject MC (R ∘Pr Q) P
      (SQ := ProfCompStrength MC R Q (SQ := SR) (SP := SQ)) (SP := SP)
      K X W Y x (ιPr[R; Q; B] (y,z))).
  - apply func_proper. split; [reflexivity |].
    exact (prof_comp_strength_inject MC R Q (SQ := SR) (SP := SQ) K Y W B y z).
Qed.

End RightGenerators.

(** ** Reassociation at Fixed Boundaries

    Keep the two inner composition families, and choose independently
    the two outer coends before and after context extension. Equality of
    maps on the full left-associated source follows from double generators;
    no full outer family or size bound on the base category is needed. *)

(** ** 固定边界上的重结合

    保留两个内层复合族，并独立选择上下文扩展前后的两个外层 coend。双重生成元
    给出整个左结合来源上的映射相等，不需要完整外层族或基范畴大小界。 *)

Section FixedSquare.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (R Q P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (SR : HasProfStrength (MC := MC) R) (SQ : HasProfStrength (MC := MC) Q)
  (SP : HasProfStrength (MC := MC) P).
Context `{HPQ : !HasProfComp C C C Q P}.
Context `{HQR : !HasProfComp C C C R Q}.
Context (K X W : C).
Context `{HLS : !HasCoend SetCat (ProfCompKernel R (Q ∘Pr P) X W)}.
Context `{HRS : !HasCoend SetCat (ProfCompKernel (R ∘Pr Q) P X W)}.
Context `{HLT : !HasCoend SetCat
  (ProfCompKernel R (Q ∘Pr P) (K ⊗ X) (K ⊗ W))}.
Context `{HRT : !HasCoend SetCat
  (ProfCompKernel (R ∘Pr Q) P (K ⊗ X) (K ⊗ W))}.

Let aS := @prof_associator C C C C R Q P HPQ HQR X W HLS HRS.
Let aT := @prof_associator C C C C R Q P HPQ HQR
  (K ⊗ X) (K ⊗ W) HLT HRT.
Let sL := @prof_comp_strength C MC R (Q ∘Pr P) SR
  (ProfCompStrength MC Q P (SQ := SQ) (SP := SP)) K X W HLT HLS.
Let sR := @prof_comp_strength C MC (R ∘Pr Q) P
  (ProfCompStrength MC R Q (SQ := SR) (SP := SQ)) SP K X W HRT HRS.

(** Context extension and reassociation give the same strengthened triple. *)

(** 上下文扩展与重结合给出同一加强后的三元组。 *)

Lemma prof_associator_strength
  : (aT ∘r sL) ≈f (sR ∘r aS).
Proof.
  apply (@prof_triple_left_hom_ext C C C C R Q P HPQ X W HLS).
  intros Y B x y z.
  change (aT (sL
    (ιcoend[ProfCompKernel R (Q ∘Pr P) X W] B
      (ιPr[Q; P; Y] (x,y),z))) ≈S
    sR (aS (ιcoend[ProfCompKernel R (Q ∘Pr P) X W] B
      (ιPr[Q; P; Y] (x,y),z)))).
  transitivity (aT
    (ιcoend[ProfCompKernel R (Q ∘Pr P) (K ⊗ X) (K ⊗ W)] (K ⊗ B)
      (ιPr[Q; P; K ⊗ Y] ((prof_strength (S := SP) K) x,(prof_strength (S := SQ) K) y),
        (prof_strength (S := SR) K) z))).
  - apply func_proper.
    exact (prof_triple_left_strength_inject MC R Q P SR SQ SP K X W Y B x y z).
  - transitivity
      (ιcoend[ProfCompKernel (R ∘Pr Q) P (K ⊗ X) (K ⊗ W)] (K ⊗ Y)
        ((prof_strength (S := SP) K) x,
          ιPr[R; Q; K ⊗ B] ((prof_strength (S := SQ) K) y,(prof_strength (S := SR) K) z))).
    + exact (prof_associator_β R Q P (K ⊗ Y) (K ⊗ B)
        ((prof_strength (S := SP) K) x) ((prof_strength (S := SQ) K) y) ((prof_strength (S := SR) K) z)).
    + symmetry. transitivity (sR
        (ιcoend[ProfCompKernel (R ∘Pr Q) P X W] Y
          (x,ιPr[R; Q; B] (y,z)))).
      * apply func_proper. exact (prof_associator_β R Q P Y B x y z).
      * exact (prof_triple_right_strength_inject MC R Q P SR SQ SP
          K X W Y B x y z).
Qed.

End FixedSquare.

(** ** Preservation and the Strong Comparison

    Four supplied composition families package the fixed square into
    preservation of the original natural reassociation. General inverse
    preservation retains its specified reverse mediator. Finally lift the
    same maps using the three strengths stored by the supplied bundles. *)

(** ** 保持性与强比较

    四个给定复合族将固定方块打包为原自然重结合的保持性。一般逆保持性保留
    指定反向中介，最后使用三个给定打包对象存储的强度提升同一映射。 *)

Section Preservation.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (R Q P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (SR : HasProfStrength (MC := MC) R) (SQ : HasProfStrength (MC := MC) Q)
  (SP : HasProfStrength (MC := MC) P).
Context `{HPQ : !HasProfComp C C C Q P}.
Context `{HQR : !HasProfComp C C C R Q}.
Context `{HL : !HasProfComp C C C R (Q ∘Pr P)}.
Context `{HR : !HasProfComp C C C (R ∘Pr Q) P}.

(** The original natural associator preserves the supplied composite strengths. *)

(** 原自然结合子保持给定复合强度。 *)

Lemma prof_associator_strength_hom
  : is_prof_strength_hom
      (SP := ProfCompStrength MC R (Q ∘Pr P)
        (SQ := SR) (SP := ProfCompStrength MC Q P (SQ := SQ) (SP := SP)))
      (SQ := ProfCompStrength MC (R ∘Pr Q) P
        (SQ := ProfCompStrength MC R Q (SQ := SR) (SP := SQ)) (SP := SP))
      (ProfAssociatorN R Q P).
Proof.
  intros K X W. exact (prof_associator_strength MC R Q P SR SQ SP K X W).
Qed.

(** The same specified inverse preserves strength by the general square theorem. *)

(** 同一指定逆由一般方块定理保持强度。 *)

Lemma prof_associator_inv_strength_hom
  : is_prof_strength_hom
      (SP := ProfCompStrength MC (R ∘Pr Q) P
        (SQ := ProfCompStrength MC R Q (SQ := SR) (SP := SQ)) (SP := SP))
      (SQ := ProfCompStrength MC R (Q ∘Pr P)
        (SQ := SR) (SP := ProfCompStrength MC Q P (SQ := SQ) (SP := SP)))
      (ProfAssociatorInvN R Q P).
Proof.
  exact (prof_strength_hom_inverse (ProfAssociatorN R Q P)
    prof_associator_strength_hom (ProfAssociator R Q P).2).
Qed.

End Preservation.

(** The strong associator uses the original ordered-triple mediators and
    their specified inverse laws, with no equality of preservation records. *)

(** 强结合子使用原有序三元中介及指定互逆律，不要求保持性记录相等。 *)

Definition StrongProfAssociator {C : Cat} (MC : HasMonoidal C)
    (R Q P : @StrongProf _ MC)
    `{HPQ : !HasProfComp C C C Q P}
    `{HQR : !HasProfComp C C C R Q}
    `{HL : !HasProfComp C C C R (Q ∘Pr P)}
    `{HR : !HasProfComp C C C (R ∘Pr Q) P}
  : StrongProfComp MC R (StrongProfComp MC Q P) ≅[@StrongProfCat _ MC]
      StrongProfComp MC (StrongProfComp MC R Q) P
  := StrongProfIso (MC := MC)
      (StrongProfComp MC R (StrongProfComp MC Q P))
      (StrongProfComp MC (StrongProfComp MC R Q) P)
      (ProfAssociatorN R Q P;
        prof_associator_strength_hom MC R Q P
          (StrongProf_hasProfStrength R)
          (StrongProf_hasProfStrength Q)
          (StrongProf_hasProfStrength P))
      (ProfAssociator R Q P).2.
