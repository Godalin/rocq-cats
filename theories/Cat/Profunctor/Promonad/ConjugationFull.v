From Cats Require Export Cat.Profunctor.Promonad.ConjugationFixed.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Detecting Fixed Conjugation through a Full Handler

    Fullness supplies Type-valued preimages for every target computation.
    A boundary commuting with the handler image therefore commutes with all
    target computations. No faithfulness or handler inverse is required. *)

(** * 通过满 Handler 检测共轭不动性

    满性为每个目标计算提供 Type 值原像。与 handler 像交换的边界因而与所有目标
    计算交换。不要求忠实性或 handler 的逆。 *)

Section FullDetection.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CQ := PromonadCompCat Q HQ.
Context (HF : is_full (PromonadMapF P Q HP HQ a Hu Hm)).
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let id_pure (X Y : C) (f : Hom X Y)
  : @carrier_equiv (Q (X,Y)) (@promonad_pure C Q HQ X Y f) (@promonad_pure C Q HQ X Y f)
  := reflexivity _.
Let id_seq (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z))
  : @carrier_equiv (Q (X,Z)) (@promonad_seq C Q HQ X Y Z x y) (@promonad_seq C Q HQ X Y Z x y)
  := reflexivity _.

(** Descend the image square through a selected preimage, using only its
    specified image equation, not equality of alternative choices. *)

(** 使用所选原像的指定像方程下降像方块，而非比较不同选择的相等。 *)

Lemma promonad_full_boundary_commutes
    (Hfix : PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a)
    (X Y : C) (y : Q (X,Y))
  : @HomEq CQ X Y (@comp CQ X Y Y (E.1 Y) y) (@comp CQ X X Y y (E.1 X)).
Proof.
  destruct (HF X Y y) as [x Hx]. change (a (X,Y) x ≈S y) in Hx.
  rewrite <- Hx. exact (fst (promonad_conjugate_fixed_iff P Q HP HQ a Hu Hm E) Hfix X Y x).
Qed.

(** Fixedness of a full handler detects fixedness of the target identity
    handler. The reverse implication only restricts the target square. *)

(** 满 handler 的不动性检测目标恒等 handler 的不动性。反向仅限制目标方块。 *)

Lemma promonad_full_conjugate_fixed_iff
  : (PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a) ↔
    (PromonadConjugateN Q Q HQ HQ IdN id_pure id_seq E ≈N IdN).
Proof.
  split.
  - intro H. apply (snd (promonad_conjugate_fixed_iff Q Q HQ HQ IdN id_pure id_seq E)).
    exact (promonad_full_boundary_commutes H).
  - intro H. apply (snd (promonad_conjugate_fixed_iff P Q HP HQ a Hu Hm E)).
    intros X Y x. exact (fst (promonad_conjugate_fixed_iff Q Q HQ HQ IdN id_pure id_seq E)
      H X Y (a (X,Y) x)).
Qed.

(** The same forward components act naturally on the actual target identity
    functor, not merely on an isomorphic identity-object presentation. *)

(** 相同正向分量自然作用于实际目标恒等函子，而非仅作用于同构的恒等对象展示。 *)

Program Definition PromonadFullBoundaryN
    (Hfix : PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a)
  : (@IdF CQ) ⇒ (@IdF CQ) := MakeNat {|nt X := E.1 X|} {|nat_naturality := _|}.
Next Obligation. exact (promonad_full_boundary_commutes Hfix X Y f). Qed.

(** Retain the given inverse operation and its original Type-valued laws. *)

(** 保留给定逆运算及其原 Type 值定律。 *)

Definition PromonadFullBoundaryIso
    (Hfix : PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a)
  : (@IdF CQ) ≅N (@IdF CQ)
  := (PromonadFullBoundaryN Hfix; λ X, E.2 X).

(** The target identity extension is an equivalent Type-valued criterion;
    no structure-category equivalence or equality of witness records is used. *)

(** 目标恒等扩张是等价的 Type 值判据；不使用结构范畴等价或见证记录相等。 *)

Lemma promonad_full_boundary_extension_iff
  : (PromonadConjugateN P Q HP HQ a Hu Hm E ≈N a) ↔
      (∃ J : (@IdF CQ) ≅N (@IdF CQ), ∀ X : C, @HomEq CQ X X (J.1 X) (E.1 X)).
Proof.
  split.
  - intro H. exists (PromonadFullBoundaryIso H). intro X. reflexivity.
  - intros [J HJ]. apply (snd (promonad_conjugate_fixed_iff P Q HP HQ a Hu Hm E)).
    intros X Y x. pose proof (nat_naturality J.1 (a (X,Y) x)) as N.
    change (@HomEq CQ X Y (@comp CQ X Y Y (J.1 Y) (a (X,Y) x))
      (@comp CQ X X Y (a (X,Y) x) (J.1 X))) in N.
    rewrite (HJ Y), (HJ X) in N. exact N.
Qed.

End FullDetection.
