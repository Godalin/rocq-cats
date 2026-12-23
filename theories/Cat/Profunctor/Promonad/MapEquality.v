From Cats Require Export
  Cat.Profunctor.Promonad.Inverse.
From Cats Require Import Cat.Isomorphism.
From Cats.Set.Category Require Import Core.

Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Equality of Operational Maps

    Compare two supplied operation-preserving maps by their specified natural
    equality. Keep both maps and both sets of law witnesses; the computational
    comparison uses identity arrows, not equality of functor records. *)

(** * 运算映射的相等

    用指定自然相等比较两个给定的保运算映射。保留两个映射及各自定律见证；计算
    比较使用恒等箭头，而非函子记录的相等。 *)

Section Equality.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a b : P ⇒ Q).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hbm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HP] y) ≈S b (X,Y) x ⋙ᵖ[HQ] b (Y,Z) y).
Context (E : a ≈N b).
Let K := PromonadCompCat Q HQ.
Let F := PromonadMapF P Q HP HQ a Hau Ham.
Let G := PromonadMapF P Q HP HQ b Hbu Hbm.

(** The specified equality supplies naturality of identity components. *)

(** 指定相等给出恒等分量的自然性。 *)

Program Definition PromonadMapEqN : F ⇒ G := MakeNat
  {|nt X := @id K X|}
  {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq K X Y
    (@comp K X Y Y (@id K Y) (a (X,Y) f))
    (@comp K X X Y (b (X,Y) f) (@id K X))).
  rewrite (@comp_id_l K), (@comp_id_r K). exact (E (X,Y) f).
Qed.

(** The inverse components are the same selected computation identities. *)

(** 逆分量为相同选定计算恒等。 *)

Definition PromonadMapEqIso : F ≅N G.
Proof.
  exists PromonadMapEqN. intro X. exists (@id K X).
  split; apply (@comp_id_l K).
Defined.

(** Pure comparisons agree after the equality comparison; no law witnesses
    are identified, even when the underlying maps happen to be identical. *)

(** 经过相等比较后，纯比较一致；即使底层映射相同，也不等同定律见证。 *)

Lemma promonad_map_eq_pure_coherence (X : C)
  : @HomEq K X X
      (@comp K X X X (PromonadMapPureN P Q HP HQ b Hbu Hbm X)
        (PromonadMapEqN X))
      (PromonadMapPureN P Q HP HQ a Hau Ham X).
Proof. apply (@comp_id_l K). Qed.

End Equality.

(** ** Comparing Selected Inverses

    Two inverse choices for one forward natural map need only agree by
    specified equality. Apply ordinary categorical inverse uniqueness
    componentwise, then reuse the operational lifting comparison. *)

(** ** 比较选定逆

    同一正向自然映射的两个逆选择只需按指定相等一致。逐分量应用一般范畴逆唯一性，
    再复用运算提升比较。 *)

Section InverseChoices.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (I J : is_nat_iso P Q a).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).

(** Uniqueness compares the stored backwards maps, not their inverse laws. *)

(** 唯一性比较所存反向映射，而非其互逆定律。 *)

Lemma promonad_inverse_choice_eq : a ^-1N I ≈N a ^-1N J.
Proof.
  intro XY. exact (@inverse_unique SetCat (P XY) (Q XY) (a XY)
    (I XY).1 (J XY).1 (fst (I XY).2) (snd (J XY).2)).
Qed.

(** Lift each original backwards map with its own transported operation laws. *)

(** 用各自运输所得的运算律提升每个原反向映射。 *)

Definition PromonadMapInverseChoiceIso
  : PromonadMapF Q P HQ HP (a ^-1N I)
      (promonad_inverse_pure P Q HP HQ (a; I) Hu)
      (promonad_inverse_seq P Q HP HQ (a; I) Hm)
    ≅N PromonadMapF Q P HQ HP (a ^-1N J)
      (promonad_inverse_pure P Q HP HQ (a; J) Hu)
      (promonad_inverse_seq P Q HP HQ (a; J) Hm)
  := PromonadMapEqIso Q P HQ HP (a ^-1N I) (a ^-1N J)
    (promonad_inverse_pure P Q HP HQ (a; I) Hu)
    (promonad_inverse_seq P Q HP HQ (a; I) Hm)
    (promonad_inverse_pure P Q HP HQ (a; J) Hu)
    (promonad_inverse_seq P Q HP HQ (a; J) Hm)
    promonad_inverse_choice_eq.

End InverseChoices.
