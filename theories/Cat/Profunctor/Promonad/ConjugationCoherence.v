From Cats Require Export
  Cat.Profunctor.Promonad.Conjugation
  Cat.Profunctor.Promonad.MapEquality.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Coherence of Operational Conjugation

    Keep the given pure boundaries and their selected inverses. Identity and
    ordered composition laws compare operational maps in NatEq and computation
    liftings by specified natural isomorphisms, never equality of law records. *)

(** * 运算共轭的相干性

    保留给定纯边界及其选定逆。恒等及有序复合律按 NatEq 比较运算映射，并通过
    指定自然同构比较计算提升，不使用定律记录相等。 *)

Section Coherence.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CQ := PromonadCompCat Q HQ.
Let Pure := PromonadPureF Q HQ.
Let unit_boundary : Pure ≅N Pure := (IdN; nat_id_iso Pure).

(** The identity boundary recovers the original map by target unit laws. *)

(** 恒等边界通过目标单位律恢复原映射。 *)

Lemma promonad_conjugate_id
  : PromonadConjugateN P Q HP HQ a Hu Hm unit_boundary ≈N a.
Proof.
  intros [X Y] x.
  change (@HomEq CQ X Y
    (@comp CQ X X Y (@comp CQ X Y Y (@id CQ Y) (a (X,Y) x)) (@id CQ X)) (a (X,Y) x)).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ). reflexivity.
Qed.

(** Compare the actual lifting without equating preservation witnesses. *)

(** 比较实际提升，不等同保持性见证。 *)

Definition PromonadConjugateIdentityIso
  : PromonadConjugateF P Q HP HQ a Hu Hm unit_boundary ≅N PromonadMapF P Q HP HQ a Hu Hm.
Proof. apply PromonadMapEqIso. exact promonad_conjugate_id. Defined.

(** ** Ordered Boundary Composition

    First conjugate by E, then by D. The forward combined boundary is E after
    D; its selected inverse is D inverse after E inverse. No commutation is used. *)

(** ** 有序边界复合

    先沿 E 再沿 D 共轭。组合正向边界为 E 在 D 之后，其选定逆为 D 逆在 E 逆之后。
    不使用交换律。 *)

Context (E D : Pure ≅N Pure).

(** Retain the supplied ordered boundary maps and composite inverse. *)

(** 保留给定有序边界映射及复合逆。 *)

Definition PromonadBoundaryComp : Pure ≅N Pure
  := (E.1 ∘Nv D.1; nat_comp_iso E.1 D.1 E.2 D.2).
Let aE := PromonadConjugateN P Q HP HQ a Hu Hm E.
Let HuE := promonad_conjugate_pure P Q HP HQ a Hu Hm E.
Let HmE := promonad_conjugate_seq P Q HP HQ a Hu Hm E.

(** Associativity compares double conjugation with the ordered single one. *)

(** 结合律将双重共轭与有序单次共轭比较。 *)

Lemma promonad_conjugate_comp
  : PromonadConjugateN P Q HP HQ aE HuE HmE D ≈N
    PromonadConjugateN P Q HP HQ a Hu Hm PromonadBoundaryComp.
Proof.
  intros [X Y] x.
  change (@HomEq CQ X Y
    (@comp CQ X X Y
      (@comp CQ X Y Y (D.2 Y).1
        (@comp CQ X X Y (@comp CQ X Y Y (E.2 Y).1 (a (X,Y) x)) (E.1 X))) (D.1 X))
    (@comp CQ X X Y
      (@comp CQ X Y Y (@comp CQ Y Y Y (D.2 Y).1 (E.2 Y).1) (a (X,Y) x))
      (@comp CQ X X X (E.1 X) (D.1 X)))).
  repeat rewrite (@comp_assoc CQ). reflexivity.
Qed.

(** The corresponding actual computation liftings compare by identities. *)

(** 对应的实际计算提升通过恒等比较。 *)

Definition PromonadConjugateCompositionIso
  : PromonadConjugateF P Q HP HQ aE HuE HmE D ≅N
    PromonadConjugateF P Q HP HQ a Hu Hm PromonadBoundaryComp.
Proof. apply PromonadMapEqIso. exact promonad_conjugate_comp. Defined.

(** Pasting the two nonidentity boundary components agrees with the direct
    combined component in target hom equality. *)

(** 拼接两个非恒等边界分量，在目标 Hom 相等中与直接组合分量一致。 *)

Lemma promonad_conjugate_boundary_paste (X : C)
  : @HomEq CQ X X
      (@comp CQ X X X ((PromonadConjugateIso P Q HP HQ a Hu Hm E).1 X)
        ((PromonadConjugateIso P Q HP HQ aE HuE HmE D).1 X))
      ((PromonadConjugateIso P Q HP HQ a Hu Hm PromonadBoundaryComp).1 X).
Proof.
  transitivity (@comp CQ X X X (E.1 X) (D.1 X)).
  - apply (@comp_proper CQ); apply promonad_conjugate_comparison.
  - symmetry. exact (promonad_conjugate_comparison P Q HP HQ a Hu Hm PromonadBoundaryComp X).
Qed.

(** ** Undoing a Supplied Boundary

    Use the original backwards maps, and their given inverse equations.
    No equality of the composed boundary with the identity record is needed. *)

(** ** 撤销给定边界

    使用原反向映射及其给定互逆方程。不要求复合边界与恒等记录相等。 *)

Definition PromonadBoundaryInv : Pure ≅N Pure
  := (E.1 ^-1N E.2; nat_inv_iso E.1 E.2).

(** Conjugating again along the selected inverse returns the original map. *)

(** 再沿选定逆共轭，返回原映射。 *)

Lemma promonad_conjugate_undo
  : PromonadConjugateN P Q HP HQ aE HuE HmE PromonadBoundaryInv ≈N a.
Proof.
  intros [X Y] x.
  change (@HomEq CQ X Y
    (@comp CQ X X Y
      (@comp CQ X Y Y (E.1 Y)
        (@comp CQ X X Y (@comp CQ X Y Y (E.2 Y).1 (a (X,Y) x)) (E.1 X))) (E.2 X).1)
    (a (X,Y) x)).
  repeat rewrite (@comp_assoc CQ).
  pose proof (snd (E.2 X).2) as EX.
  pose proof (snd (E.2 Y).2) as EY.
  change (@HomEq CQ X X (@comp CQ X X X (E.1 X) (E.2 X).1) (@id CQ X)) in EX.
  change (@HomEq CQ Y Y (@comp CQ Y Y Y (E.1 Y) (E.2 Y).1) (@id CQ Y)) in EY.
  rewrite EX, (@comp_id_r CQ).
  rewrite <- (@comp_assoc CQ X Y Y Y (E.1 Y) (E.2 Y).1 (a (X,Y) x)).
  rewrite EY, (@comp_id_l CQ). reflexivity.
Qed.

(** Compare the actual restored computation lifting with the original. *)

(** 将实际恢复的计算提升与原提升比较。 *)

Definition PromonadConjugateUndoIso
  : PromonadConjugateF P Q HP HQ aE HuE HmE PromonadBoundaryInv ≅N
    PromonadMapF P Q HP HQ a Hu Hm.
Proof. apply PromonadMapEqIso. exact promonad_conjugate_undo. Defined.

End Coherence.
