From Cats Require Export
  Cat.Profunctor.Promonad.Core
  Cat.Profunctor.Strength.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Strength Compatibility of Promonad Operations

    A supplied strength preserves pure lifting and sequential pairing.
    These equations concern the original operations and value equality;
    they do not choose coends, compare law records or restrict base Hom
    levels to the value universes. *)

(** * Promonad 运算的强度相容性

    给定强度保持纯提升及顺序配对。这些方程使用原运算及值相等，不选择 coend、
    不比较定律记录，也不将基范畴 Hom 层级限制于值宇宙。 *)

Minks.Mixin IsPromonadStrength@{u p +} {C : Cat} (MC : HasMonoidal C)
    {P : Fct ((C^op) ×C C) (SetCat@{u p _ _})}
    (H : HasPromonadOps P) (SP : HasProfStrength (MC := MC) P)
  :=
  (** Context extension of a pure arrow is pure left tensoring. *)

  (** 纯箭头的上下文扩展是左张量作用的纯提升。 *)

  { promonad_strength_pure {X Y : C} (Z : C) (f : Hom X Y)
      : (prof_strength (S := SP) Z) pureᵖ[H; f] ≈S pureᵖ[H; Z ⊲ f]

  (** Extend context through each computation without exchanging effects. *)

  (** 将上下文穿过每个计算，不交换效应。 *)

  ; promonad_strength_seq {X Y W : C}
      (Z : C) (x : P (X,Y)) (y : P (Y,W))
      : (prof_strength (S := SP) Z) (x ⋙ᵖ[H] y) ≈S
          (prof_strength (S := SP) Z) x ⋙ᵖ[H] (prof_strength (S := SP) Z) y
  }.

Arguments promonad_strength_pure {_ _ _ _ _} _ {_ _} _ _.
Arguments promonad_strength_seq {_ _ _ _ _} _ {_ _ _} _ _ _.
