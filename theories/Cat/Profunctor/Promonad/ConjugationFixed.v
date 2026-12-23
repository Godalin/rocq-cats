From Cats Require Export Cat.Profunctor.Promonad.Conjugation.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Fixed Operational Maps and Computational Automorphisms

    A pure boundary need not commute with effects. Recognize exactly when
    its conjugation fixes a given operational map: its original components
    then extend to a natural automorphism of the actual computation lifting. *)

(** * 不动运算映射与计算自同构

    纯边界不必与效应交换。识别其共轭何时保持给定运算映射不变：此时原分量可
    扩张为实际计算提升的自然自同构。 *)

Section Fixed.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CQ := PromonadCompCat Q HQ.
Let F := PromonadMapF P Q HP HQ a Hu Hm.
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).

(** Naturality of the accepted nonidentity comparison gives its boundary
    equation, after replacing components by their specified boundary values. *)

(** 已接收非恒等比较的自然性给出边界方程，分量按指定相等换为原边界值。 *)

Lemma promonad_conjugate_boundary_equation (X Y : C) (x : P (X,Y))
  : @HomEq CQ X Y
      (@comp CQ X Y Y (E.1 Y) (PromonadConjugateN P Q HP HQ a Hu Hm E (X,Y) x))
      (@comp CQ X X Y (a (X,Y) x) (E.1 X)).
Proof.
  pose proof (nat_naturality (PromonadConjugateIso P Q HP HQ a Hu Hm E).1 x) as N.
  change (@HomEq CQ X Y
    (@comp CQ X Y Y ((PromonadConjugateIso P Q HP HQ a Hu Hm E).1 Y)
      (PromonadConjugateN P Q HP HQ a Hu Hm E (X,Y) x))
    (@comp CQ X X Y (a (X,Y) x) ((PromonadConjugateIso P Q HP HQ a Hu Hm E).1 X))) in N.
  rewrite (promonad_conjugate_comparison P Q HP HQ a Hu Hm E Y),
    (promonad_conjugate_comparison P Q HP HQ a Hu Hm E X) in N. exact N.
Qed.

(** Fixedness is equivalent to the computational naturality square for the
    given boundary components, without native equality of operations. *)

(** 不动性等价于给定边界分量的计算自然性方块，不要求运算原生相等。 *)

Lemma promonad_conjugate_fixed_iff
  : (PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a) ↔
      (∀ (X Y : C) (x : P (X,Y)), @HomEq CQ X Y
        (@comp CQ X Y Y (E.1 Y) (a (X,Y) x))
        (@comp CQ X X Y (a (X,Y) x) (E.1 X))).
Proof.
  split.
  - intros H X Y x.
    transitivity (@comp CQ X Y Y (E.1 Y) (PromonadConjugateN P Q HP HQ a Hu Hm E (X,Y) x)).
    + apply (@comp_proper CQ); [reflexivity|symmetry; exact (H (X,Y) x)].
    + apply promonad_conjugate_boundary_equation.
  - intros H [X Y] x. apply (@iso_cancel_l CQ Y Y X (E.1 Y; E.2 Y)).
    transitivity (@comp CQ X X Y (a (X,Y) x) (E.1 X)).
    + apply promonad_conjugate_boundary_equation.
    + symmetry. exact (H X Y x).
Qed.

(** ** The Same Selected Computational Automorphism

    Fix the NatEq witness. Build the natural map with the original forward
    components and retain the original selected inverse components. *)

(** ** 相同选定计算自同构

    固定 NatEq 见证。使用原正向分量构造自然映射，并保留原选定逆分量。 *)

Context (Hfix : PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a).

Program Definition PromonadFixedBoundaryN : F ⇒ F := MakeNat
  {|nt X := E.1 X|}
  {|nat_naturality := _|}.
Next Obligation.
  exact (fst promonad_conjugate_fixed_iff Hfix X Y f).
Qed.

(** No inverse reconstruction or new inverse choice is required. *)

(** 无需重建逆或新选逆。 *)

Definition PromonadFixedBoundaryIso : F ≅N F := (PromonadFixedBoundaryN; λ X, E.2 X).

(** Restriction along pure lifting recovers the given boundary square. *)

(** 沿纯提升限制，恢复给定边界方块。 *)

Lemma promonad_fixed_boundary_pure
  : (PromonadMapPureN P Q HP HQ a Hu Hm ∘Nv (PromonadFixedBoundaryN ∘Nr PromonadPureF P HP)) ≈N
    (E.1 ∘Nv PromonadMapPureN P Q HP HQ a Hu Hm).
Proof.
  intro X. change (@HomEq CQ X X (@comp CQ X X X (@id CQ X) (E.1 X))
    (@comp CQ X X X (E.1 X) (@id CQ X))).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ). reflexivity.
Qed.

End Fixed.

(** ** A Type-Valued Extension Criterion

    A computational automorphism whose forward components agree with the given
    pure boundary is exactly the required extension. Keep the whole witness. *)

(** ** Type 值扩张判据

    正向分量按指定相等符合给定纯边界的计算自同构，恰为所需扩张。保留完整见证。 *)

Section ExtensionCriterion.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CQ := PromonadCompCat Q HQ.
Let F := PromonadMapF P Q HP HQ a Hu Hm.
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).

(** The criterion does not compare either native inverse or proof records. *)

(** 判据不比较原生逆或证明记录。 *)

Lemma promonad_conjugate_extension_iff
  : (∃ J : F ≅N F, ∀ X : C, @HomEq CQ X X (J.1 X) (E.1 X)) ↔
    (PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a).
Proof.
  split.
  - intros [J HJ]. apply (snd (promonad_conjugate_fixed_iff P Q HP HQ a Hu Hm E)).
    intros X Y x. pose proof (nat_naturality J.1 x) as N.
    change (@HomEq CQ X Y (@comp CQ X Y Y (J.1 Y) (a (X,Y) x))
      (@comp CQ X X Y (a (X,Y) x) (J.1 X))) in N.
    rewrite (HJ Y), (HJ X) in N. exact N.
  - intro H. exists (PromonadFixedBoundaryIso P Q HP HQ a Hu Hm E H).
    intro X. reflexivity.
Qed.

End ExtensionCriterion.
