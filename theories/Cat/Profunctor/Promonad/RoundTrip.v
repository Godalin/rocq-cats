From Cats Require Export
  Cat.Profunctor.Promonad.OfArrow
  Cat.Profunctor.Strength.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Returning an Operational Profunctor

    The Hom profunctor of the derived pure functor contains explicit lifts
    of the original computation values. Unit equations identify its actions
    with the given profunctor actions, without identifying structure records. *)

(** * 运算 Profunctor 的返回

    导出纯函子的 Hom profunctor 包含原计算值的显式提升。单位方程将其作用
    与给定 profunctor 作用比较，不识别结构记录。 *)

Section Operations.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P).
Let F := PromonadPureF P H.

(** The returned profunctor reuses the existing functor-induced construction. *)

(** 返回的 profunctor 复用已有函子诱导构造。 *)

Definition PromonadReturn : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  := FctHomProf F F.

(** Original unit laws compare the returned two-sided action with dimap. *)

(** 原单位律将返回的双侧作用与 dimap 比较。 *)

Lemma promonad_return_dimap {X X' Y Y' : C}
    (f : Hom X' X) (g : Hom Y Y') (x : PromonadReturn (X,Y))
  : lower (dimap[PromonadReturn; f; g] x) ≈S dimap[P; f; g] (lower x).
Proof.
  change (pureᵖ[H; f] ⋙ᵖ[H] (lower x ⋙ᵖ[H] pureᵖ[H; g]) ≈S
    dimap[P; f; g] (lower x)).
  transitivity (lmap[P; f] (lower x ⋙ᵖ[H] pureᵖ[H; g])).
  - apply (promonad_unit_l (isPromonadOps H)).
  - transitivity (lmap[P; f] (rmap[P; g] (lower x))).
    + apply func_proper. apply (promonad_unit_r (isPromonadOps H)).
    + symmetry. exact (prof_dimap_l_r P f g (lower x)).
Qed.

(** Lowering is natural for the original actions. *)

(** 降低对原作用自然。 *)

Program Definition PromonadReturnLowerN : PromonadReturn ⇒ P
  := MakeNat
    {|nt '(X,Y) := MakeFunS_resp {|resp_func x := lower x|}|}
    {|nat_naturality := _|}.
Next Obligation. intros x y E. exact (lower E). Qed.
Next Obligation.
  destruct X as [X1 X2], Y as [Y1 Y2].
  destruct f as [f g]. intros x.
  exact (promonad_return_dimap f g x).
Qed.

(** Raising retains the same original value, with no representative choice. *)

(** 提升保留同一原值，不选择代表。 *)

Program Definition PromonadReturnRaiseN : P ⇒ PromonadReturn
  := MakeNat
    {|nt '(X,Y) := MakeFunS_resp {|resp_func x := Lift x|}|}
    {|nat_naturality := _|}.
Next Obligation. intros x y E. exact (Lift E). Qed.
Next Obligation.
  destruct X as [X1 X2], Y as [Y1 Y2].
  destruct f as [f g]. intros x. refine {|lower := _|}.
  symmetry. exact (promonad_return_dimap f g (Lift x)).
Qed.

(** The comparison stores lowering as its specified inverse. *)

(** 比较将降低存为指定逆。 *)

Definition PromonadReturnIso : P ≅N PromonadReturn.
Proof.
  exists PromonadReturnRaiseN. intros [X Y]. exists (PromonadReturnLowerN (X,Y)).
  split.
  - intro x. reflexivity.
  - intro x. exact (Lift (reflexivity (lower x))).
Defined.

(** Raising pure arrows keeps precisely the supplied pure operation. *)

(** 提升纯箭头恰好保留给定纯运算。 *)

Lemma promonad_return_pure {X Y : C} (f : Hom X Y)
  : PromonadReturnRaiseN (X,Y) pureᵖ[H; f] ≈S
      pureᵖ[FctHasPromonadOps F; f].
Proof. reflexivity. Qed.

(** Raising sequencing preserves its order and original chosen operation. *)

(** 提升顺序组合保留其次序及原选定运算。 *)

Lemma promonad_return_seq {X Y Z : C} (x : P (X,Y)) (y : P (Y,Z))
  : PromonadReturnRaiseN (X,Z) (x ⋙ᵖ[H] y) ≈S
      PromonadReturnRaiseN (X,Y) x ⋙ᵖ[FctHasPromonadOps F]
        PromonadReturnRaiseN (Y,Z) y.
Proof. reflexivity. Qed.

(** Lowering pure arrows recovers the supplied pure operation. *)

(** 降低纯箭头恢复给定纯运算。 *)

Lemma promonad_return_lower_pure {X Y : C} (f : Hom X Y)
  : PromonadReturnLowerN (X,Y) pureᵖ[FctHasPromonadOps F; f] ≈S pureᵖ[H; f].
Proof. reflexivity. Qed.

(** Lowering sequencing also preserves the original execution order. *)

(** 降低顺序组合也保持原执行次序。 *)

Lemma promonad_return_lower_seq {X Y Z : C}
    (x : PromonadReturn (X,Y)) (y : PromonadReturn (Y,Z))
  : PromonadReturnLowerN (X,Z) (x ⋙ᵖ[FctHasPromonadOps F] y) ≈S
      PromonadReturnLowerN (X,Y) x ⋙ᵖ[H] PromonadReturnLowerN (Y,Z) y.
Proof. reflexivity. Qed.

End Operations.

(** ** The Same Selected Strength

    Fix a monoidal base and supplied compatible strength. The returned
    context action reads that strength through the reconstructed Arrow;
    both comparison directions preserve it on the original values. *)

(** ** 同一选定强度

    固定幺半基及给定相容强度。返回的上下文作用通过重建 Arrow 读取该强度，
    两个比较方向都在原值上保持它。 *)

Section Strength.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P) (SP : HasProfStrength (MC := MC) P).
Context (HS : IsPromonadStrength MC H SP).
Let A := ArrowOfPromonadOps MC P H SP HS.

(** The returned strength has exactly the lifted selected context action. *)

(** 返回强度恰为提升后的选定上下文作用。 *)

Definition PromonadReturnStrength : HasProfStrength (MC := MC) (PromonadReturn P H)
  := ArrowProfStrength MC A.

(** Raising commutes with that same context action. *)

(** 提升与该相同上下文作用交换。 *)

Lemma promonad_return_raise_strength
  : is_prof_strength_hom (SP := SP) (SQ := PromonadReturnStrength) (PromonadReturnRaiseN P H).
Proof. intros Z X Y x. reflexivity. Qed.

(** Lowering also commutes with that same selected context action. *)

(** 降低也与该相同选定上下文作用交换。 *)

Lemma promonad_return_lower_strength
  : is_prof_strength_hom (SP := PromonadReturnStrength) (SQ := SP) (PromonadReturnLowerN P H).
Proof. intros Z X Y x. reflexivity. Qed.

End Strength.
