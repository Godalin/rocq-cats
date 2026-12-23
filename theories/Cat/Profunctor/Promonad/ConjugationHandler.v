From Cats Require Export
  Cat.Profunctor.Promonad.Conjugation
  Cat.Profunctor.Promonad.MapComposition
  Cat.Profunctor.Promonad.MapEquality.
From Cats Require Import
  Cat.Core
  Cat.Functor.Transport.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Sending Pure Boundaries through a Handler

    Transport naturality across the existing pure comparison. The selected
    forward and inverse components are images under the original computation
    functor, not a new inverse choice. No fullness or faithfulness is needed. *)

(** * 经 Handler 传递纯边界

    经已有纯比较运输自然性。所选正向及逆分量是原计算函子下的像，而非新选逆。
    不要求满性或忠实性。 *)

Section Boundary.
Universes u p.
Context {C : Cat} (Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HQ : HasPromonadOps Q) (HR : HasPromonadOps R) (b : Q ⇒ R).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y).
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let CQ := PromonadCompCat Q HQ.
Let CR := PromonadCompCat R HR.
Let F := PromonadMapF Q R HQ HR b Hbu Hbm.
Let T := PromonadMapPureIso Q R HQ HR b Hbu Hbm.
Let I : PromonadPureF R HR ≅N (F ∘F PromonadPureF Q HQ)
  := (T.1 ^-1N T.2; nat_inv_iso T.1 T.2).
Let beta := F ∘Nl E.1.

(** The identity pure-comparison boundaries give the transported square. *)

(** 恒等纯比较边界给出运输方块。 *)

Lemma promonad_handler_boundary_square (X : C)
  : @HomEq CR X X
      (@comp CR X X X (I.1 X) (b (X,X) (E.1 X)))
      (@comp CR X X X (beta X) (I.1 X)).
Proof.
  change (@HomEq CR X X (@comp CR X X X (@id CR X) (b (X,X) (E.1 X)))
    (@comp CR X X X (b (X,X) (E.1 X)) (@id CR X))).
  rewrite (@comp_id_l CR), (@comp_id_r CR). reflexivity.
Qed.

(** Keep the direct image component while deriving its naturality generally. *)

(** 保留直接像分量，并通过一般理论导出自然性。 *)

Program Definition PromonadHandlerBoundaryN
  : PromonadPureF R HR ⇒ PromonadPureF R HR := MakeNat
    {|nt X := b (X,X) (E.1 X)|}
    {|nat_naturality := _|}.
Next Obligation.
  exact (nt_naturality_boundary I.1 I beta (λ X, b (X,X) (E.1 X))
    promonad_handler_boundary_square f).
Qed.

(** Functorial preservation of isomorphisms retains images of selected inverses. *)

(** 函子保持同构，保留选定逆的像。 *)

Definition PromonadHandlerBoundaryIso : PromonadPureF R HR ≅N PromonadPureF R HR
  := (PromonadHandlerBoundaryN; λ X, fct_is_iso F (E.1 X) (E.2 X)).
End Boundary.

(** * Postcomposition and Fixedness

    Fix an operational map and a second handler. Sequencing preservation
    intertwines conjugation; a faithful second handler additionally reflects
    fixedness. No handler inverse or coends are assumed. *)

(** * 后复合及不动性

    固定运算映射及第二个 handler。顺序保持性使共轭相容；忠实的第二个 handler
    还反射不动性。不预设 handler 逆或 coend。 *)

Section Postcomposition.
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
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let EB := PromonadHandlerBoundaryIso Q R HQ HR b Hbu Hbm E.
Let Hcu := promonad_map_comp_pure P Q R HP HQ HR a b Hau Hbu.
Let Hcm := promonad_map_comp_seq P Q R HP HQ HR a b Ham Hbm.
Let aE := PromonadConjugateN P Q HP HQ a Hau Ham E.
Let HuE := promonad_conjugate_pure P Q HP HQ a Hau Ham E.
Let HmE := promonad_conjugate_seq P Q HP HQ a Hau Ham E.

(** Both sides keep the original image of each boundary and its inverse. *)

(** 两侧均保留每个边界及其逆的原像映射。 *)

Lemma promonad_conjugate_post
  : (b ∘Nv aE) ≈N PromonadConjugateN P R HP HR (b ∘Nv a) Hcu Hcm EB.
Proof.
  intros [X Y] x.
  change (b (X,Y) (E.1 X ⋙ᵖ[HQ] (a (X,Y) x ⋙ᵖ[HQ] (E.2 Y).1)) ≈S
    b (X,X) (E.1 X) ⋙ᵖ[HR] (b (X,Y) (a (X,Y) x) ⋙ᵖ[HR] b (Y,Y) (E.2 Y).1)).
  transitivity (b (X,X) (E.1 X) ⋙ᵖ[HR] b (X,Y) (a (X,Y) x ⋙ᵖ[HQ] (E.2 Y).1)).
  - exact (Hbm X X Y (E.1 X) (a (X,Y) x ⋙ᵖ[HQ] (E.2 Y).1)).
  - exact (@promonad_seq_proper C R HR X X Y
      (b (X,X) (E.1 X)) (b (X,X) (E.1 X)) (reflexivity _)
      (b (X,Y) (a (X,Y) x ⋙ᵖ[HQ] (E.2 Y).1))
      (b (X,Y) (a (X,Y) x) ⋙ᵖ[HR] b (Y,Y) (E.2 Y).1)
      (Hbm X Y Y (a (X,Y) x) (E.2 Y).1)).
Qed.

(** Compare the actual composite and conjugate computation liftings. *)

(** 比较实际复合及共轭计算提升。 *)

Definition PromonadConjugatePostIso
  : PromonadMapComposeF P Q R HP HQ HR aE b HuE HmE Hbu Hbm ≅N
    PromonadConjugateF P R HP HR (b ∘Nv a) Hcu Hcm EB.
Proof. apply PromonadMapEqIso. exact promonad_conjugate_post. Defined.

(** A faithful handler detects fixedness of the original map, using the
    preceding compatibility rather than cancelling native functions. *)

(** 忠实 handler 利用前述相容性检测原映射不动性，而非消去原生函数。 *)

Lemma promonad_faithful_conjugate_fixed_iff
    (HF : is_faithful (PromonadMapF Q R HQ HR b Hbu Hbm))
  : (aE ≈N a) ↔ (PromonadConjugateN P R HP HR (b ∘Nv a) Hcu Hcm EB ≈N (b ∘Nv a)).
Proof.
  split.
  - intros H [X Y] x.
    transitivity (b (X,Y) (aE (X,Y) x)).
    + symmetry. exact (promonad_conjugate_post (X,Y) x).
    + change (b (X,Y) (aE (X,Y) x) ≈S b (X,Y) (a (X,Y) x)).
      apply func_proper. exact (H (X,Y) x).
  - intros H [X Y] x. apply (HF X Y).
    transitivity (PromonadConjugateN P R HP HR (b ∘Nv a) Hcu Hcm EB (X,Y) x).
    + exact (promonad_conjugate_post (X,Y) x).
    + exact (H (X,Y) x).
Qed.
End Postcomposition.
