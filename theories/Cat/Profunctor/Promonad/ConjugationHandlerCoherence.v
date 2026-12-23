From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationHandler
  Cat.Profunctor.Promonad.ConjugationCoherence.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Coherence of Boundary Mapping through Handlers

    Use the original mapped components and selected inverses. General functor
    identity/composition laws supply the ordered boundary laws; handler fusion
    retains the same nested image operations. No witness records are equated. *)

(** * 边界经 Handler 映射的相干性

    使用原映射分量及选定逆。一般函子恒等及复合律给出有序边界律；handler 融合
    保留相同嵌套像运算。不等同见证记录。 *)

Section BoundaryLaws.
Universes u p.
Context {C : Cat} (Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HQ : HasPromonadOps Q) (HR : HasPromonadOps R) (b : Q ⇒ R).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y).
Let CQ := PromonadCompCat Q HQ.
Let CR := PromonadCompCat R HR.
Let F := PromonadMapF Q R HQ HR b Hbu Hbm.

(** The unit boundary maps to the unit only by the functor identity law. *)

(** 单位边界仅按函子恒等律映为单位。 *)

Lemma promonad_handler_boundary_id
  : (PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm
      (IdN; nat_id_iso (PromonadPureF Q HQ))).1 ≈N IdN.
Proof.
  intro X. change (@HomEq CR X X (b (X,X) (@id CQ X)) (@id CR X)).
  exact (@fmap_id _ _ _ _ (@isFct CQ CR F) X).
Qed.

Context (E D : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let EB := PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm E.
Let DB := PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm D.

(** Both inverse routes keep exactly the original inverse image values. *)

(** 两条逆路径保留完全相同的原逆像值。 *)

Lemma promonad_handler_boundary_inv
  : (PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm (PromonadBoundaryInv Q HQ E)).1 ≈N
      (PromonadBoundaryInv R HR EB).1.
Proof. intro X. reflexivity. Qed.

(** Mapping ordered forward composition uses the existing functor law. *)

(** 映射有序正向复合使用已有函子律。 *)

Lemma promonad_handler_boundary_comp
  : (PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm (PromonadBoundaryComp Q HQ E D)).1 ≈N
      (PromonadBoundaryComp R HR EB DB).1.
Proof.
  intro X. exact (@fmap_comp CQ CR F _ (isFct F) X X X (E.1 X) (D.1 X)).
Qed.

(** Compare inverse composition in its reversed, not commuted, order. *)

(** 按逆序而非交换次序比较逆复合。 *)

Lemma promonad_handler_boundary_comp_inverse (X : C)
  : @HomEq CR X X
      ((PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm (PromonadBoundaryComp Q HQ E D)).2 X).1
      ((PromonadBoundaryComp R HR EB DB).2 X).1.
Proof.
  exact (@fmap_comp CQ CR F _ (isFct F) X X X (D.2 X).1 (E.2 X).1).
Qed.
End BoundaryLaws.

(** ** Identity Handler

    Preserve the supplied inverse values. Identity-handler preservation laws
    are derived separately; no record equality is used. *)

(** ** 恒等 Handler

    保留给定逆值。恒等 handler 的保持律单独导出，不使用记录相等。 *)

Section IdentityHandler.
Context {C : Cat} (Q : Fct ((C^op) ×C C) SetCat) (HQ : HasPromonadOps Q).
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let Hu (X Y : C) (f : Hom X Y)
  : @carrier_equiv (Q (X,Y)) (@promonad_pure C Q HQ X Y f) (@promonad_pure C Q HQ X Y f) := reflexivity _.
Let Hm (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z))
  : @carrier_equiv (Q (X,Z)) (@promonad_seq C Q HQ X Y Z x y) (@promonad_seq C Q HQ X Y Z x y) := reflexivity _.

(** The forward boundary is unchanged in specified natural equality. *)

(** 正向边界在指定自然相等中不变。 *)

Lemma promonad_identity_handler_boundary
  : (PromonadHandlerBoundaryIso Q Q HQ HQ IdN Hu Hm E).1 ≈N E.1.
Proof. intro X. reflexivity. Qed.

(** The selected inverse is likewise unchanged, not reselected. *)

(** 选定逆同样不变，并未重新选择。 *)

Lemma promonad_identity_handler_inverse
  : ((PromonadHandlerBoundaryIso Q Q HQ HQ IdN Hu Hm E).1 ^-1N
      (PromonadHandlerBoundaryIso Q Q HQ HQ IdN Hu Hm E).2) ≈N (E.1 ^-1N E.2).
Proof. intro X. reflexivity. Qed.
End IdentityHandler.

(** ** Two Handler Fusion

    Keep the two original handlers, their composite and both layers of
    selected inverse images. No equivalence of handler structures is asserted. *)

(** ** 双 Handler 融合

    保留两个原 handler、其复合及两层选定逆像。不声称 handler 结构等价。 *)

Section Fusion.
Universes u p.
Context {C : Cat} (P Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (HR : HasPromonadOps R).
Context (a : P ⇒ Q) (b : Q ⇒ R).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y).
Context (E : PromonadPureF P HP ≅N PromonadPureF P HP).
Let Hcu := promonad_map_comp_pure P Q R HP HQ HR a b Hau Hbu.
Let Hcm := promonad_map_comp_seq P Q R HP HQ HR a b Ham Hbm.
Let EA := PromonadHandlerBoundaryIso P Q HP HQ a Hau Ham E.
Let iterated := PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm EA.
Let direct := PromonadHandlerBoundaryIso P R HP HR (b ∘Nv a) Hcu Hcm E.

(** The two forward routes retain the same nested component images. *)

(** 两条正向路径保留相同嵌套分量像。 *)

Lemma promonad_handler_boundary_fusion : iterated.1 ≈N direct.1.
Proof. intro X. reflexivity. Qed.

(** The inverse routes retain the same original selected inverse images too. *)

(** 逆路径也保留相同原选定逆的像。 *)

Lemma promonad_handler_inverse_fusion
  : (iterated.1 ^-1N iterated.2) ≈N (direct.1 ^-1N direct.2).
Proof. intro X. reflexivity. Qed.
End Fusion.
