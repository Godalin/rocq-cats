From Cats Require Export
  Cat.Profunctor.Promonad.Arrow.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Computational Functors of Operational Maps

    A given natural map preserving pure lifting and sequencing acts on the
    same value objects and the original computation hom-setoids. Naturality
    already supplies respectfulness; no new coend or structure is chosen. *)

(** * 运算映射的计算函子

    给定保持纯提升及顺序运算的自然映射作用于相同值对象及原计算 Hom 广集。
    自然变换已有保相等性，不另选 coend 或结构。 *)

Section Functor.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.

(** The arrow map is the original component, with its original Proper data. *)

(** 态射映射为原分量，保留其原保相等数据。 *)

Program Definition PromonadMapF : Fct CP CQ
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := a (X,Y) f
    ; isFct :=
        {|fmap_proper X Y := func_proper (a (X,Y))
        ; fmap_id := _; fmap_comp := _
        |}
    |}.
Next Obligation. exact (Hu X X (id[X])). Qed.
Next Obligation. exact (Hm X Y Z g f). Qed.

(** The selected pure functors compare naturally through identity arrows. *)

(** 选定纯函子通过恒等箭头自然比较。 *)

Program Definition PromonadMapPureN
  : (PromonadMapF ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ
  := MakeNat {|nt X := @id CQ X|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq CQ X Y
    (@comp CQ X Y Y (@id CQ Y) (a (X,Y) pureᵖ[HP; f]))
    (@comp CQ X X Y pureᵖ[HQ; f] (@id CQ X))).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ). exact (Hu X Y f).
Qed.

(** The specified inverse components are the same computation identities. *)

(** 指定逆分量为相同计算恒等箭头。 *)

Definition PromonadMapPureIso
  : (PromonadMapF ∘F PromonadPureF P HP) ≅N PromonadPureF Q HQ.
Proof.
  exists PromonadMapPureN. intro X. exists (@id CQ X).
  split; apply (@comp_id_l CQ).
Defined.

End Functor.

(** ** Compatibility with the Supplied Contexts

    Fix compatible strengths and their given preservation square. The
    computational functor commutes with the two reconstructed Arrow context
    actions on original values; no cartesian or symmetric data is used. *)

(** ** 与给定上下文的相容性

    固定相容强度及给定保持方块。计算函子在原值上与两个重建 Arrow 的上下文作用
    交换，不使用笛卡尔或对称数据。 *)

Section Context.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (SP : HasProfStrength (MC := MC) P) (SQ : HasProfStrength (MC := MC) Q).
Context (HPs : IsPromonadStrength MC HP SP) (HQs : IsPromonadStrength MC HQ SQ).
Context (Ha : is_prof_strength_hom (SP := SP) (SQ := SQ) a).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Let AP := ArrowOfPromonadOps MC P HP SP HPs.
Let AQ := ArrowOfPromonadOps MC Q HQ SQ HQs.
Let F := PromonadMapF P Q HP HQ a Hu Hm.

(** The original strength square is exactly the computational context law. *)

(** 原强度方块恰好为计算上下文律。 *)

Lemma promonad_map_context {X Y : C} (Z : C) (f : P (X,Y))
  : @fmap CP CQ F (Z ⊗ X) (Z ⊗ Y)
      (@arrow_context C CP MC AP (Arrow_hasArrow AP) X Y Z f)
    ≈ @arrow_context C CQ MC AQ
        (Arrow_hasArrow AQ) X Y Z (@fmap CP CQ F X Y f).
Proof. exact (Ha Z X Y f). Qed.

End Context.
