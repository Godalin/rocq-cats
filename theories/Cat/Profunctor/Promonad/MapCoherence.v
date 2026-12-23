From Cats Require Export
  Cat.Profunctor.Promonad.MapEquality
  Cat.Profunctor.Promonad.MapComposition.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Coherence of Computational Map Comparisons

    Identity-component comparisons compose and commute with lifting a
    composite operational map. All equalities are NatEq, retaining each
    supplied preservation witness and the original maps. *)

(** * 计算映射比较的相干性

    恒等分量比较可拼接，并与复合运算映射的提升交换。所有相等均为 NatEq，
    保留各个给定保持性见证与原映射。 *)

Section Coherence.
Universes u p.
Context {C : Cat} (P Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (HR : HasPromonadOps R).
Context (a : P ⇒ Q).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (b : P ⇒ Q).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hbm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HP] y) ≈S b (X,Y) x ⋙ᵖ[HQ] b (Y,Z) y).
Context (c : P ⇒ Q).
Context (Hcu : ∀ (X Y : C) (f : Hom X Y), c (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hcm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  c (X,Z) (x ⋙ᵖ[HP] y) ≈S c (X,Y) x ⋙ᵖ[HQ] c (Y,Z) y).
Context (d : Q ⇒ R).
Context (Hdu : ∀ (X Y : C) (f : Hom X Y), d (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hdm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  d (X,Z) (x ⋙ᵖ[HQ] y) ≈S d (X,Y) x ⋙ᵖ[HR] d (Y,Z) y).
Context (E : a ≈N b) (D : b ≈N c).
Let K := PromonadCompCat Q HQ.
Let L := PromonadCompCat R HR.
Let A := PromonadMapF P Q HP HQ a Hau Ham.
Let B := PromonadMapF P Q HP HQ b Hbu Hbm.
Let G := PromonadMapF Q R HQ HR d Hdu Hdm.
Let e := PromonadMapEqN P Q HP HQ a b Hau Ham Hbu Hbm E.
Let f := PromonadMapEqN P Q HP HQ b c Hbu Hbm Hcu Hcm D.

(** Reflexive comparison agrees with the identity transformation. *)

(** 自反比较与恒等变换一致。 *)

Lemma promonad_map_eq_id
  : PromonadMapEqN P Q HP HQ a a Hau Ham Hau Ham (reflexivity a) ≈N (@IdN _ _ A).
Proof. intro X. reflexivity. Qed.

(** A pasted comparison agrees with the direct comparison along transitivity. *)

(** 拼接比较与沿传递性的直接比较一致。 *)

Lemma promonad_map_eq_comp
  : (f ∘Nv e) ≈N PromonadMapEqN P Q HP HQ a c Hau Ham Hcu Hcm (transitivity E D).
Proof. intro X. apply (@comp_id_l K). Qed.

(** Postcomposition transports the given equality through the respectful
    component, rather than identifying the original natural maps. *)

(** 后复合通过保相等分量运输给定相等，而非等同原自然映射。 *)

Lemma promonad_map_eq_post : (d ∘Nv a) ≈N (d ∘Nv b).
Proof. intros XY x. change (d XY (a XY x) ≈S d XY (b XY x)).
  apply func_proper. exact (E XY x). Qed.

Let direct := PromonadMapEqN P R HP HR (d ∘Nv a) (d ∘Nv b)
  (promonad_map_comp_pure P Q R HP HQ HR a d Hau Hdu)
  (promonad_map_comp_seq P Q R HP HQ HR a d Ham Hdm)
  (promonad_map_comp_pure P Q R HP HQ HR b d Hbu Hdu)
  (promonad_map_comp_seq P Q R HP HQ HR b d Hbm Hdm)
  promonad_map_eq_post.
Let ca := PromonadMapComposeN P Q R HP HQ HR a d Hau Ham Hdu Hdm.
Let cb := PromonadMapComposeN P Q R HP HQ HR b d Hbu Hbm Hdu Hdm.

(** The postcomposition square commutes with the original composite-lifting
    comparisons. Functor identity preservation, not record equality, closes it. *)

(** 后复合方块与原复合提升比较交换。用函子保持恒等闭合，而非记录相等。 *)

Lemma promonad_map_eq_post_coherence
  : (cb ∘Nv direct) ≈N ((G ∘Nl e) ∘Nv ca).
Proof.
  intro X. change (@HomEq L X X
    (@comp L X X X (@id L X) (@id L X))
    (@comp L X X X (@fmap K L G X X (@id K X)) (@id L X))).
  apply (@comp_proper L); [|reflexivity].
  symmetry. exact (@fmap_id _ _ _ _ (@isFct K L G) X).
Qed.

End Coherence.

(** ** Precomposition

    Keep an incoming operational map; comparison components are evaluated
    at its unchanged objects, without any new compatibility evidence. *)

(** ** 前复合

    保留传入运算映射；在其未改变的对象上读取比较分量，无需新的相容性见证。 *)

Section Precomposition.
Universes u p.
Context {C : Cat} (P Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (HR : HasPromonadOps R).
Context (a : P ⇒ Q).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (b : P ⇒ Q).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hbm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HP] y) ≈S b (X,Y) x ⋙ᵖ[HQ] b (Y,Z) y).
Context (d : R ⇒ P).
Context (Hdu : ∀ (X Y : C) (f : Hom X Y), d (X,Y) pureᵖ[HR; f] ≈S pureᵖ[HP; f]).
Context (Hdm : ∀ (X Y Z : C) (x : R (X,Y)) (y : R (Y,Z)),
  d (X,Z) (x ⋙ᵖ[HR] y) ≈S d (X,Y) x ⋙ᵖ[HP] d (Y,Z) y).
Context (E : a ≈N b).
Let K := PromonadCompCat Q HQ.
Let G := PromonadMapF R P HR HP d Hdu Hdm.
Let e := PromonadMapEqN P Q HP HQ a b Hau Ham Hbu Hbm E.

(** Evaluate the supplied equality on the original incoming image. *)

(** 在原传入像上应用给定相等。 *)

Lemma promonad_map_eq_pre : (a ∘Nv d) ≈N (b ∘Nv d).
Proof. intros XY x. exact (E XY (d XY x)). Qed.

Let direct := PromonadMapEqN R Q HR HQ (a ∘Nv d) (b ∘Nv d)
  (promonad_map_comp_pure R P Q HR HP HQ d a Hdu Hau)
  (promonad_map_comp_seq R P Q HR HP HQ d a Hdm Ham)
  (promonad_map_comp_pure R P Q HR HP HQ d b Hdu Hbu)
  (promonad_map_comp_seq R P Q HR HP HQ d b Hdm Hbm) promonad_map_eq_pre.
Let ca := PromonadMapComposeN R P Q HR HP HQ d a Hdu Hdm Hau Ham.
Let cb := PromonadMapComposeN R P Q HR HP HQ d b Hdu Hdm Hbu Hbm.

(** Precomposition commutes with the same selected composite comparisons. *)

(** 前复合与相同选定复合比较交换。 *)

Lemma promonad_map_eq_pre_coherence
  : (cb ∘Nv direct) ≈N ((e ∘Nr G) ∘Nv ca).
Proof. intro X. reflexivity. Qed.

End Precomposition.
