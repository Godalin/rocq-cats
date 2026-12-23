From Cats Require Export
  Cat.Profunctor.Promonad.Monoid.
From Cats Require Import
  Cat.Core
  Cat.Profunctor.Compose.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Comparing Operational Morphism Diagrams

    Keep the supplied natural map. Pure preservation is its unit diagram;
    sequencing preservation is its multiplication diagram on the same
    chosen coends. No new morphism structure or choice is introduced. *)

(** * 运算态射图的比较

    保留给定自然映射。纯保持性就是单位图，顺序保持性就是同一选定 coend 上的
    乘法图。不引入新态射结构或选择。 *)

Section Unit.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).

(** Component evaluation identifies the pure and unit conditions. *)

(** 分量求值将纯保持条件与单位条件对应。 *)

Lemma promonad_hom_unit_iff
  : (a ∘Nv PromonadUnitN P HP) ≈N PromonadUnitN Q HQ ↔
      ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f].
Proof.
  split.
  - intros E X Y f. exact (E (X,Y) (Lift f)).
  - intros E [X Y] [f]. exact (E X Y f).
Qed.

End Unit.

(** ** Multiplication on the Given Coends

    Fix only the two self-composition families. Generator equations give
    both directions of the comparison on full coend sources. *)

(** ** 给定 Coend 上的乘法

    只固定两个自复合族。生成元方程在完整 coend 来源上给出比较的两个方向。 *)

Section Multiplication.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context `{CP : !HasProfComp C C C P P} `{CQ : !HasProfComp C C C Q Q}.

(** The original input map and mediator evaluate to mapped sequencing. *)

(** 原输入映射与中介求值为映射后的顺序运算。 *)

Lemma promonad_hom_mapped_mul {X Y Z : C} (x : P (X,Y)) (y : P (Y,Z))
  : promonad_coend_mul Q HQ (ProfCompMapN a a (X,Z) (ιPr[P; P; Y] (x,y))) ≈S
      a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y.
Proof.
  transitivity (promonad_coend_mul Q HQ (ιPr[Q; Q; Y] (a (X,Y) x,a (Y,Z) y))).
  - apply func_proper. exact (@prof_comp_map_inject C C C P Q P Q CP CQ a a X Y Z x y).
  - exact (@promonad_coend_mul_β C Q HQ X Z
      (@hasProfCompCoend C C C Q Q CQ X Z) Y (a (X,Y) x) (a (Y,Z) y)).
Qed.

(** Sequencing preservation is equivalent to the complete multiplication
    square, without changing the natural map or comparing law records. *)

(** 顺序保持等价于完整乘法方块，不改变自然映射或比较定律记录。 *)

Lemma promonad_hom_mul_iff
  : (a ∘Nv PromonadCompN P HP) ≈N
      (PromonadCompN Q HQ ∘Nv ProfCompMapN a a) ↔
      ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
        a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y.
Proof.
  split.
  - intros E X Y Z x y.
    transitivity (a (X,Z) (promonad_coend_mul P HP (ιPr[P; P; Y] (x,y)))).
    + symmetry. apply func_proper. exact (@promonad_coend_mul_β C P HP X Z
        (@hasProfCompCoend C C C P P CP X Z) Y x y).
    + transitivity (promonad_coend_mul Q HQ
        (ProfCompMapN a a (X,Z) (ιPr[P; P; Y] (x,y)))).
      * exact (E (X,Z) (ιPr[P; P; Y] (x,y))).
      * exact (promonad_hom_mapped_mul x y).
  - intros E [X Z].
    change ((a (X,Z) ∘r promonad_coend_mul P HP) ≈f
      (promonad_coend_mul Q HQ ∘r ProfCompMapN a a (X,Z))).
    apply (@prof_comp_hom_ext C C C P P X Z
      (@hasProfCompCoend C C C P P CP X Z) (Q (X,Z))).
    intros Y [x y].
    change (a (X,Z) (promonad_coend_mul P HP (ιPr[P; P; Y] (x,y))) ≈S
      promonad_coend_mul Q HQ (ProfCompMapN a a (X,Z) (ιPr[P; P; Y] (x,y)))).
    transitivity (a (X,Z) (x ⋙ᵖ[HP] y)).
    + apply func_proper. exact (@promonad_coend_mul_β C P HP X Z
        (@hasProfCompCoend C C C P P CP X Z) Y x y).
    + transitivity (a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
      * exact (E X Y Z x y).
      * symmetry. exact (promonad_hom_mapped_mul x y).
Qed.

End Multiplication.

(** ** The Same Strength-Preserving Map

    Work in the existing conditional strong monoidal category. The given
    subset arrow already carries strength preservation. Its two monoid
    diagrams correspond precisely to pure and sequencing preservation. *)

(** ** 同一保持强度的映射

    在已有条件强幺半范畴中工作。给定子集箭头已经携带强度保持性，其两个幺半群
    图恰好对应纯保持及顺序保持。 *)

Section Strong.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
    HasProfComp C C C Q P).
Context (P Q : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC)).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q).
Context (SP : IsPromonadStrength MC HP (StrongProf_hasProfStrength P)).
Context (SQ : IsPromonadStrength MC HQ (StrongProf_hasProfStrength Q)).
Context (a : StrongProfHomS (MC := MC) P Q).
Let K := StrongProfCat C (MC := MC).
Let SM := StrongProfMonoidal MC HC.
Let OP := StrongPromonadMonoidObj MC HC P HP SP.
Let OQ := StrongPromonadMonoidObj MC HC Q HQ SQ.

(** The input arrow and its supplied strength witness are retained on
    both sides; only the two preservation predicates are compared. *)

(** 两侧保留输入箭头及给定强度见证，只比较两个保持谓词。 *)

Lemma strong_promonad_hom_iff
  : @is_monoid_hom K SM OP OQ a ↔
      (∀ (X Y : C) (f : Hom X Y), a.1 (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]) ∧
      (∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
        a.1 (X,Z) (x ⋙ᵖ[HP] y) ≈S a.1 (X,Y) x ⋙ᵖ[HQ] a.1 (Y,Z) y).
Proof.
  split.
  - intros [Eu Em]. split.
    + apply (fst (promonad_hom_unit_iff P Q HP HQ a.1)). exact Eu.
    + apply (fst (@promonad_hom_mul_iff C P Q HP HQ a.1 (HC P P) (HC Q Q))).
      change (@HomEq K _ _ (@comp K _ _ _ a (m[OP]))
        (@comp K _ _ _ (m[OQ])
          (@StrongProfCompMap C MC P Q P Q (HC P P) (HC Q Q) a a))).
      transitivity (@comp K _ _ _ (m[OQ])
        (tensor_map (IM := HasMonoidal_interchange SM) a a)).
      * exact Em.
      * apply (@comp_proper K); [reflexivity|].
        exact (@strong_prof_monoidal_map C MC HC P Q P Q a a).
  - intros [Eu Em]. split.
    + exact (snd (promonad_hom_unit_iff P Q HP HQ a.1) Eu).
    + change (@HomEq K _ _ (@comp K _ _ _ a (m[OP]))
        (@comp K _ _ _ (m[OQ])
          (tensor_map (IM := HasMonoidal_interchange SM) a a))).
      transitivity (@comp K _ _ _ (m[OQ])
        (@StrongProfCompMap C MC P Q P Q (HC P P) (HC Q Q) a a)).
      * exact (snd (@promonad_hom_mul_iff C P Q HP HQ a.1 (HC P P) (HC Q Q)) Em).
      * symmetry. apply (@comp_proper K); [reflexivity|].
        exact (@strong_prof_monoidal_map C MC HC P Q P Q a a).
Qed.

End Strong.
