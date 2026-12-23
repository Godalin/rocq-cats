From Cats Require Export
  Cat.Profunctor.Promonad.Map.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Selected Inverses of Operational Maps

    Keep the supplied natural isomorphism, including its selected inverse.
    Preservation transports through its designated inverse equations; no
    equality of functions, operation records or witnesses is required. *)

(** * 运算映射的选定逆

    保留给定自然同构及其选定逆。保持性经指定互逆方程运输，不要求函数、运算记录
    或见证相等。 *)

Section Inverse.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (I : P ≅N Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), I.1 (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  I.1 (X,Z) (x ⋙ᵖ[HP] y) ≈S I.1 (X,Y) x ⋙ᵖ[HQ] I.1 (Y,Z) y).
Let b := I.1 ^-1N I.2.

(** The given inverse preserves the same selected pure operations. *)

(** 给定逆保持相同选定纯运算。 *)

Lemma promonad_inverse_pure (X Y : C) (f : Hom X Y)
  : b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HP; f].
Proof.
  transitivity (b (X,Y) (I.1 (X,Y) pureᵖ[HP; f])).
  - apply func_proper. symmetry. exact (Hu X Y f).
  - exact (fst ((I.2 (X,Y)).2) pureᵖ[HP; f]).
Qed.

(** Sequencing preservation is transported using both inverse equations. *)

(** 顺序保持性使用两个互逆方程运输。 *)

Lemma promonad_inverse_seq (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z))
  : b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HP] b (Y,Z) y.
Proof.
  transitivity (b (X,Z) (I.1 (X,Y) (b (X,Y) x) ⋙ᵖ[HQ] I.1 (Y,Z) (b (Y,Z) y))).
  - apply func_proper. apply promonad_seq_proper.
    + symmetry. exact (snd ((I.2 (X,Y)).2) x).
    + symmetry. exact (snd ((I.2 (Y,Z)).2) y).
  - transitivity (b (X,Z) (I.1 (X,Z) (b (X,Y) x ⋙ᵖ[HP] b (Y,Z) y))).
    + apply func_proper. symmetry. exact (Hm X Y Z (b (X,Y) x) (b (Y,Z) y)).
    + exact (fst ((I.2 (X,Z)).2) (b (X,Y) x ⋙ᵖ[HP] b (Y,Z) y)).
Qed.

Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Let F := PromonadMapF P Q HP HQ I.1 Hu Hm.
Let G := PromonadMapF Q P HQ HP b promonad_inverse_pure promonad_inverse_seq.

(** The selected inverse maps back computations; identity components compare
    the composite functor with the identity in designated equality. *)

(** 选定逆将计算映回；恒等分量在指定相等中将复合函子与恒等比较。 *)

Program Definition PromonadMapInverseLeftN : (G ∘F F) ⇒ (@IdF CP)
  := MakeNat {|nt X := @id CP X|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq CP X Y
    (@comp CP X Y Y (@id CP Y) (b (X,Y) (I.1 (X,Y) f)))
    (@comp CP X X Y f (@id CP X))).
  rewrite (@comp_id_l CP), (@comp_id_r CP).
  exact (fst ((I.2 (X,Y)).2) f).
Qed.

(** The forward composite is compared using the other supplied inverse law. *)

(** 正向复合使用另一条给定互逆律比较。 *)

Program Definition PromonadMapInverseRightN : (F ∘F G) ⇒ (@IdF CQ)
  := MakeNat {|nt X := @id CQ X|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq CQ X Y
    (@comp CQ X Y Y (@id CQ Y) (I.1 (X,Y) (b (X,Y) f)))
    (@comp CQ X X Y f (@id CQ X))).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ).
  exact (snd ((I.2 (X,Y)).2) f).
Qed.

(** Retain identity inverse components for the first comparison. *)

(** 为第一个比较保留恒等逆分量。 *)

Definition PromonadMapInverseLeftIso : (G ∘F F) ≅N (@IdF CP).
Proof.
  exists PromonadMapInverseLeftN. intro X. exists (@id CP X).
  split; apply (@comp_id_l CP).
Defined.

(** Retain identity inverse components for the second comparison. *)

(** 为第二个比较保留恒等逆分量。 *)

Definition PromonadMapInverseRightIso : (F ∘F G) ≅N (@IdF CQ).
Proof.
  exists PromonadMapInverseRightN. intro X. exists (@id CQ X).
  split; apply (@comp_id_l CQ).
Defined.

End Inverse.
