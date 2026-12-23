From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationHandler
  Cat.Profunctor.Promonad.StrongConjugation.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Strong Handler Compatibility of Conjugation

    Map a compatible pure boundary through the given strong handler. Derive
    its context equation from the original square; no second inverse-context
    condition, fullness or faithfulness is required. *)

(** * 共轭的强 Handler 相容性

    将相容纯边界经给定强 handler 映射。由原方块导出其上下文方程；无需第二个
    逆上下文条件、满性或忠实性。 *)

Section StrongHandler.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (HR : HasPromonadOps R).
Context (a : P ⇒ Q) (b : Q ⇒ R).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y).
Context (SP : HasProfStrength (MC := MC) P) (SQ : HasProfStrength (MC := MC) Q)
  (SR : HasProfStrength (MC := MC) R).
Context (Ha : is_prof_strength_hom (SP := SP) (SQ := SQ) a)
  (Hb : is_prof_strength_hom (SP := SQ) (SQ := SR) b).
Context (HSQ : IsPromonadStrength MC HQ SQ) (HSR : IsPromonadStrength MC HR SR).
Let CQ := PromonadCompCat Q HQ.
Let CR := PromonadCompCat R HR.
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Context (HE : ∀ (Z X : C), @HomEq CQ (Z ⊗ X) (Z ⊗ X)
  (E.1 (Z ⊗ X)) ((prof_strength (S := SQ) Z) (E.1 X))).
Let EB := PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm E.

(** The original handler square transports forward context compatibility. *)

(** 原 handler 方块运输正向上下文相容性。 *)

Lemma promonad_handler_boundary_context (Z X : C)
  : @HomEq CR (Z ⊗ X) (Z ⊗ X) (EB.1 (Z ⊗ X)) ((prof_strength (S := SR) Z) (EB.1 X)).
Proof.
  change (b (Z ⊗ X,Z ⊗ X) (E.1 (Z ⊗ X)) ≈S (prof_strength (S := SR) Z) (b (X,X) (E.1 X))).
  transitivity (b (Z ⊗ X,Z ⊗ X) ((prof_strength (S := SQ) Z) (E.1 X))).
  - apply func_proper. exact (HE Z X).
  - exact (Hb Z X X (E.1 X)).
Qed.

Let K := StrongProfCat C (MC := MC).
Let PP := MakeStrongProf P SP.
Let QQ := MakeStrongProf Q SQ.
Let RR := MakeStrongProf R SR.
Let aE := StrongPromonadConjugateMap MC P Q HP HQ a Hau Ham SP SQ Ha HSQ E HE.
Let Hcu := promonad_map_comp_pure P Q R HP HQ HR a b Hau Hbu.
Let Hcm := promonad_map_comp_seq P Q R HP HQ HR a b Ham Hbm.
Let Hcb := prof_strength_hom_comp (SP := SP) (SQ := SQ) (SR := SR) b a Hb Ha.

(** Keep the actual composite of the original handler with the conjugate map. *)

(** 保留原 handler 与共轭映射的实际复合。 *)

Definition StrongPromonadConjugatePostMap : StrongProfHomS (MC := MC) PP RR
  := @comp K PP QQ RR (b; Hb) aE.

(** The direct route uses the derived image boundary, on the same strengths. *)

(** 直接路径在相同强度上使用导出的像边界。 *)

Definition StrongPromonadConjugateImageMap : StrongProfHomS (MC := MC) PP RR
  := StrongPromonadConjugateMap MC P R HP HR (b ∘Nv a) Hcu Hcm SP SR Hcb HSR
    EB promonad_handler_boundary_context.

(** The ordinary comparison lifts through inherited natural hom equality. *)

(** 通常比较经继承的自然 Hom 相等提升。 *)

Lemma strong_promonad_conjugate_post
  : @HomEq K PP RR StrongPromonadConjugatePostMap StrongPromonadConjugateImageMap.
Proof. exact (promonad_conjugate_post P Q R HP HQ HR a b Hau Ham Hbu Hbm E). Qed.

(** ** Actual Monoid Homomorphisms

    Only the final layer needs the selected coends and source compatibility.
    Compare the two actual homomorphisms without identifying their law records. *)

(** ** 实际单体态射

    仅最终层需要选定 coend 及源相容性。比较两个实际同态，不等同其定律记录。 *)

Context (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
  HasProfComp C C C Q P).
Context (HSP : IsPromonadStrength MC HP SP).
Let SM := StrongProfMonoidal MC HC.
Let OP := StrongPromonadMonoidObj MC HC PP HP HSP.
Let OQ := StrongPromonadMonoidObj MC HC QQ HQ HSQ.
Let OR := StrongPromonadMonoidObj MC HC RR HR HSR.

(** Use the supplied handler's operation laws for both full diagrams. *)

(** 使用给定 handler 运算律证明两个完整交换图。 *)

Lemma strong_conjugate_handler_hom : @is_monoid_hom K SM OQ OR (b; Hb).
Proof.
  apply (snd (strong_promonad_hom_iff MC HC QQ RR HQ HR HSQ HSR (b; Hb))).
  exact (Hbu,Hbm).
Qed.

(** Compose the actual monoid arrows using the general composition theorem. *)

(** 用一般复合定理复合实际单体态射。 *)

Definition StrongPromonadConjugatePostHom : @MonoidHomS K SM OP OR
  := @monoid_hom_comp K SM OP OQ OR ((b; Hb); strong_conjugate_handler_hom)
    (aE; strong_promonad_conjugate_hom MC P Q HP HQ a Hau Ham SP SQ Ha HSQ E HE HC HSP).

(** Direct conjugation has the same endpoints and selected coends. *)

(** 直接共轭具有相同端点及选定 coend。 *)

Definition StrongPromonadConjugateImageHom : @MonoidHomS K SM OP OR
  := (StrongPromonadConjugateImageMap;
      strong_promonad_conjugate_hom MC P R HP HR (b ∘Nv a) Hcu Hcm SP SR Hcb HSR
        EB promonad_handler_boundary_context HC HSP).

(** Hom equality forgets only the distinct preservation witnesses. *)

(** Hom 相等只忘却不同保持性见证。 *)

Lemma strong_promonad_conjugate_post_hom_eq
  : @carrier_equiv (@MonoidHomS K SM OP OR) StrongPromonadConjugatePostHom StrongPromonadConjugateImageHom.
Proof. exact strong_promonad_conjugate_post. Qed.
End StrongHandler.
