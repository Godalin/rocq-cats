From Cats Require Export
  Cat.Profunctor.Promonad.Map.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Composition of Operational Maps

    Keep the two supplied natural maps. Their original vertical composite
    preserves operations, and its computational lifting compares with the
    composite liftings by identity components, without comparing law records. *)

(** * 运算映射的复合

    保留两个给定自然映射。原竖直复合保持运算，其计算提升通过恒等分量与提升后
    的复合比较，不比较定律记录。 *)

Section Composition.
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

(** Pure preservation composes through the original respectful component. *)

(** 纯保持性通过原保相等分量复合。 *)

Lemma promonad_map_comp_pure (X Y : C) (f : Hom X Y)
  : (b ∘Nv a) (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HR; f].
Proof.
  change (b (X,Y) (a (X,Y) pureᵖ[HP; f]) ≈S pureᵖ[HR; f]).
  transitivity (b (X,Y) pureᵖ[HQ; f]).
  - apply func_proper. exact (Hau X Y f).
  - exact (Hbu X Y f).
Qed.

(** Sequencing preservation composes in the original execution order. *)

(** 顺序保持性按原执行次序复合。 *)

Lemma promonad_map_comp_seq (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z))
  : (b ∘Nv a) (X,Z) (x ⋙ᵖ[HP] y) ≈S
      (b ∘Nv a) (X,Y) x ⋙ᵖ[HR] (b ∘Nv a) (Y,Z) y.
Proof.
  change (b (X,Z) (a (X,Z) (x ⋙ᵖ[HP] y)) ≈S
    b (X,Y) (a (X,Y) x) ⋙ᵖ[HR] b (Y,Z) (a (Y,Z) y)).
  transitivity (b (X,Z) (a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y)).
  - apply func_proper. exact (Ham X Y Z x y).
  - exact (Hbm X Y Z (a (X,Y) x) (a (Y,Z) y)).
Qed.

Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Let CR := PromonadCompCat R HR.
Let F := PromonadMapF P Q HP HQ a Hau Ham.
Let G := PromonadMapF Q R HQ HR b Hbu Hbm.

(** Lift the same composite map, retaining its original Proper evidence. *)

(** 提升同一复合映射，保留其原保相等见证。 *)

Definition PromonadMapComposeF : Fct CP CR
  := PromonadMapF P R HP HR (b ∘Nv a) promonad_map_comp_pure promonad_map_comp_seq.

(** Identity arrows compare the two actual liftings naturally. *)

(** 恒等箭头自然比较两个实际提升。 *)

Program Definition PromonadMapComposeN : PromonadMapComposeF ⇒ (G ∘F F)
  := MakeNat {|nt X := @id CR X|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq CR X Y
    (@comp CR X Y Y (@id CR Y) (b (X,Y) (a (X,Y) f)))
    (@comp CR X X Y (b (X,Y) (a (X,Y) f)) (@id CR X))).
  rewrite (@comp_id_l CR), (@comp_id_r CR). reflexivity.
Qed.

(** Retain the same identities as specified inverse components. *)

(** 将相同恒等保留为指定逆分量。 *)

Definition PromonadMapComposeIso : PromonadMapComposeF ≅N (G ∘F F).
Proof.
  exists PromonadMapComposeN. intro X. exists (@id CR X).
  split; apply (@comp_id_l CR).
Defined.

(** Direct pure comparison equals pasting the two pure comparisons.
    Object boundaries are the same selected value object on both paths. *)

(** 直接纯比较等于两个纯比较的拼接，两条路径的对象边界为相同选定值对象。 *)

Lemma promonad_map_comp_pure_coherence (X : C)
  : @HomEq CR X X
      (PromonadMapPureN P R HP HR (b ∘Nv a) promonad_map_comp_pure promonad_map_comp_seq X)
      (@comp CR X X X (PromonadMapPureN Q R HQ HR b Hbu Hbm X)
        (@fmap CQ CR G X X (PromonadMapPureN P Q HP HQ a Hau Ham X))).
Proof.
  change (@HomEq CR X X (@id CR X)
    (@comp CR X X X (@id CR X) (@fmap CQ CR G X X (@id CQ X)))).
  symmetry. transitivity (@comp CR X X X (@id CR X) (@id CR X)).
  - apply (@comp_proper CR); [reflexivity|].
    exact (@fmap_id _ _ _ _ (@isFct CQ CR G) X).
  - apply (@comp_id_l CR).
Qed.

End Composition.

(** ** Identity Map Comparison

    For fixed operations, the identity natural map lifts to the same
    computations. Compare its functor with identity by a natural isomorphism. *)

(** ** 恒等映射比较

    固定运算后，恒等自然映射提升为相同计算，通过自然同构比较其函子与恒等。 *)

Section Identity.
Context {C : Cat} (P : Fct ((C^op) ×C C) SetCat) (H : HasPromonadOps P).
Let K := PromonadCompCat P H.
Let F := PromonadMapF P P H H IdN
  (λ X Y f, reflexivity pureᵖ[H; f])
  (λ X Y Z x y, reflexivity (x ⋙ᵖ[H] y)).

(** All components and their selected inverses are computation identities. *)

(** 所有分量及其选定逆都是计算恒等。 *)

Program Definition PromonadMapIdentityN : F ⇒ (@IdF K) := MakeNat
  {|nt X := @id K X|}
  {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq K X Y (@comp K X Y Y (@id K Y) f)
    (@comp K X X Y f (@id K X))).
  rewrite (@comp_id_l K), (@comp_id_r K). reflexivity.
Qed.

(** No equality of identity and lifted functor-law records is used. *)

(** 不使用恒等与提升函子定律记录的相等。 *)

Definition PromonadMapIdentityIso : F ≅N (@IdF K).
Proof.
  exists PromonadMapIdentityN. intro X. exists (@id K X).
  split; apply (@comp_id_l K).
Defined.

End Identity.
