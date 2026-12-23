From Cats Require Export
  Cat.Profunctor.Promonad.Strength
  Cat.Profunctor.Parameter
  Cat.Profunctor.Compose
  Cat.Profunctor.Parameter.
From Cats Require Import
  Cat.Core
  Cat.Profunctor.Compose
  Cat.Profunctor.Associator
  Cat.Profunctor.Strength.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Sequencing on Chosen Composition Coends

    Descend the existing respectful sequencing along its derived balance
    law. The original coend mediator supplies computation and uniqueness;
    neither new coend existence nor tensor preservation is assumed. *)

(** * 选定复合 Coend 上的顺序运算

    沿导出的平衡律下降已有保相等顺序运算。原 coend 中介提供计算与唯一性，
    不假设新的 coend 存在或张量保持性。 *)

Section Operations.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P).

(** The same selected sequencing is a cowedge at each pair of outer ends. *)

(** 同一选定顺序运算在每对外端处组成余楔。 *)

Definition PromonadSeqCowedge (X Z : C)
  : Cowedge (ProfCompKernel P P X Z) (P (X,Z))
  := ProfCompCowedge P P (λ Y, @promonad_seq_resp C P H X Y Z)
      (λ Y Y' h x y, promonad_seq_balance P H h x y).

(** A single selected coend suffices for the multiplication component. *)

(** 单个选定 coend 足以给出乘法分量。 *)

Definition promonad_coend_mul {X Z : C}
    `{HC : !HasCoend SetCat (ProfCompKernel P P X Z)}
  : coend[ProfCompKernel P P X Z] →r P (X,Z)
  := prof_comp_desc P P (PromonadSeqCowedge X Z).

(** The mediator evaluates each generating pair by the original operation. *)

(** 中介用原运算求值每个生成对。 *)

Lemma promonad_coend_mul_β {X Z : C}
    `{HC : !HasCoend SetCat (ProfCompKernel P P X Z)}
    (Y : C) (x : P (X,Y)) (y : P (Y,Z))
  : promonad_coend_mul (ιPr[P; P; Y] (x,y)) ≈S x ⋙ᵖ[H] y.
Proof. exact (prof_comp_desc_β P P (PromonadSeqCowedge X Z) Y (x,y)). Qed.

(** The full-source map is determined by its original sequencing values. *)

(** 整个来源上的映射由原顺序运算值确定。 *)

Lemma promonad_coend_mul_unique {X Z : C}
    `{HC : !HasCoend SetCat (ProfCompKernel P P X Z)}
    (f : coend[ProfCompKernel P P X Z] →r P (X,Z))
    (Hf : ∀ (Y : C) (x : P (X,Y)) (y : P (Y,Z)),
      f (ιPr[P; P; Y] (x,y)) ≈S x ⋙ᵖ[H] y)
  : f ≈f promonad_coend_mul.
Proof.
  apply (prof_comp_hom_ext P P). intros Y [x y].
  transitivity (x ⋙ᵖ[H] y); [exact (Hf Y x y)|].
  symmetry. apply promonad_coend_mul_β.
Qed.

(** Endpoint compatibility follows from the already derived sequencing laws. *)

(** 端点相容性来自已导出的顺序运算定律。 *)

Lemma promonad_seq_dimap {X X' Y Z Z' : C}
    (f : Hom X' X) (g : Hom Z Z') (x : P (X,Y)) (y : P (Y,Z))
  : dimap[P; f; g] (x ⋙ᵖ[H] y) ≈S
      lmap[P; f] x ⋙ᵖ[H] rmap[P; g] y.
Proof.
  transitivity (lmap[P; f] (rmap[P; g] (x ⋙ᵖ[H] y))).
  - exact (prof_dimap_l_r P f g (x ⋙ᵖ[H] y)).
  - transitivity (lmap[P; f] (x ⋙ᵖ[H] rmap[P; g] y)).
    + apply func_proper. apply promonad_seq_rmap.
    + apply promonad_seq_lmap.
Qed.

End Operations.

(** ** Multiplication as a Natural Transformation

    A supplied self-composition family provides its endpoint components.
    Generator computation and the original boundary-action equation imply
    naturality on the complete chosen coends. *)

(** ** 作为自然变换的乘法

    给定自复合族提供端点分量。生成元计算与原边界作用方程导出整个选定 coend
    上的自然性。 *)

Section Naturality.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) `{HC : !HasProfComp C C C P P}.

(** Multiplication uses exactly the selected mediator at each boundary. *)

(** 乘法在每个边界处恰好使用选定中介。 *)

Program Definition PromonadCompN : (P ∘Pr P) ⇒ P
  := MakeNat {|nt '(X,Z) := promonad_coend_mul P H|} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [X Z], Y as [X' Z'], f as [f g].
  change ((promonad_coend_mul P H ∘r dimap[P ∘Pr P; f; g]) ≈f
    (dimap[P; f; g] ∘r promonad_coend_mul P H)).
  apply (@prof_comp_hom_ext C C C P P X Z
    (@hasProfCompCoend C C C P P HC X Z) (P (X',Z'))).
  intros Y [x y].
  change (promonad_coend_mul P H
    (dimap[P ∘Pr P; f; g] (ιPr[P; P; Y] (x,y))) ≈S
    dimap[P; f; g] (promonad_coend_mul P H (ιPr[P; P; Y] (x,y)))).
  rewrite prof_comp_dimap_inject, !promonad_coend_mul_β.
  symmetry. apply promonad_seq_dimap.
Qed.

End Naturality.

(** ** Associativity on Complete Composite Sources

    Choose the original self-composition and its two outer triple families.
    Double-generator extensionality transports the original sequencing
    associativity through the original reassociation map. *)

(** ** 完整复合来源上的结合律

    选择原自复合及两个外层三元族。双生成元外延性通过原重结合映射运输原顺序
    运算结合律。 *)

Section Associativity.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) `{HC : !HasProfComp C C C P P}.
Context `{HL : !HasProfComp C C C P (P ∘Pr P)}.
Context `{HR : !HasProfComp C C C (P ∘Pr P) P}.
Let m := PromonadCompN P H.
Let a := @ProfAssociatorN C C C C P P P HC HC HL HR.

(** Both complete paths multiply the same three original values in order. *)

(** 两条完整路径按次序相乘同样三个原值。 *)

Lemma promonad_coend_mul_assoc
  : (m ∘Nv ProfCompMapN IdN m) ≈N
      (m ∘Nv ProfCompMapN m IdN ∘Nv a).
Proof.
  intros [X W].
  change ((m (X,W) ∘r ProfCompMapN IdN m (X,W)) ≈f
    (m (X,W) ∘r ProfCompMapN m IdN (X,W) ∘r a (X,W))).
  apply (@prof_triple_left_hom_ext C C C C P P P HC X W
    (@hasProfCompCoend C C C P (P ∘Pr P) HL X W) (P (X,W))).
  intros Y Z x y z.
  change (promonad_coend_mul P H
      (ProfCompMapN IdN m (X,W)
        (ιPr[P; P ∘Pr P; Z] (ιPr[P; P; Y] (x,y),z))) ≈S
    promonad_coend_mul P H
      (ProfCompMapN m IdN (X,W)
        (prof_associator P P P
          (ιPr[P; P ∘Pr P; Z] (ιPr[P; P; Y] (x,y),z))))).
  rewrite (@prof_associator_β C C C C P P P HC HC X W
    (@hasProfCompCoend C C C P (P ∘Pr P) HL X W)
    (@hasProfCompCoend C C C (P ∘Pr P) P HR X W) Y Z x y z).
  rewrite (@prof_comp_map_inject C C C P P (P ∘Pr P) P HL HC
    IdN m X Z W (ιPr[P; P; Y] (x,y)) z).
  rewrite (@prof_comp_map_inject C C C (P ∘Pr P) P P P HR HC
    m IdN X Y W x (ιPr[P; P; Z] (y,z))).
  change (promonad_coend_mul P H
      (ιPr[P; P; Z] (promonad_coend_mul P H (ιPr[P; P; Y] (x,y)),z)) ≈S
    promonad_coend_mul P H
      (ιPr[P; P; Y] (x,promonad_coend_mul P H (ιPr[P; P; Z] (y,z))))).
  rewrite !promonad_coend_mul_β.
  exact (promonad_assoc (isPromonadOps H) x y z).
Qed.

End Associativity.

(** ** Strength Preservation

    Supply only the self-composition family and the chosen compatible
    strength. The generator square extends over each full source coend;
    tensor preservation of coends is not needed. *)

(** ** 强度保持

    只给出自复合族和选定相容强度。生成元方块延拓到每个完整来源 coend，
    不需要张量保持 coend。 *)

Section Strength.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) (SP : HasProfStrength (MC := MC) P).
Context (HS : IsPromonadStrength MC H SP).
Context `{HC : !HasProfComp C C C P P}.

(** Multiplication preserves precisely the supplied composite strength. *)

(** 乘法恰好保持给定的复合强度。 *)

Lemma promonad_coend_mul_strength
  : is_prof_strength_hom (SP := ProfCompStrength MC P P (SQ := SP) (SP := SP)) (SQ := SP)
      (PromonadCompN P H).
Proof.
  intros Z X Y.
  apply (@prof_comp_hom_ext C C C P P X Y
    (@hasProfCompCoend C C C P P HC X Y) (P (Z ⊗ X,Z ⊗ Y))).
  intros B [x y].
  change (promonad_coend_mul P H
    (prof_comp_strength MC P P (SQ := SP) (SP := SP) Z X Y (ιPr[P; P; B] (x,y))) ≈S
    (prof_strength (S := SP) Z) (promonad_coend_mul P H (ιPr[P; P; B] (x,y)))).
  rewrite prof_comp_strength_inject, !promonad_coend_mul_β.
  symmetry. exact (promonad_strength_seq HS Z x y).
Qed.

End Strength.
