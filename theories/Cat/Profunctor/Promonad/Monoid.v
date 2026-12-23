From Cats Require Export
  Cat.Profunctor.Promonad.Unit
  Cat.Profunctor.StrongMonoidal
  Cat.Monoidal.Monoid.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Conditional Strong Promonad Monoid Objects

    Assemble the accepted multiplication and unit diagrams in the existing
    monoidal category of strong profunctors. The supplied strong-pair coend
    choices and stored strength are retained, without a global model choice. *)

(** * 条件强 Promonad 幺半群对象

    在已有强 profunctor 幺半范畴中装配已验收的乘法与单位图。保留给定强对象对
    的 coend 选择及所存强度，不作全局模型选择。 *)

Section Assembly.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).
Context (P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC).
Context (H : HasPromonadOps P).
Context (HS : IsPromonadStrength MC H (StrongProf_hasProfStrength P)).
Let K := @StrongProfCat _ MC.
Let SM := StrongProfMonoidal MC HC.
#[local] Existing Instance SM.
Let t Q P := @StrongProfComp C MC Q P (HC Q P).

(** The unit is the original pure lift, with its derived strength square. *)

(** 单位为原纯提升，带有其导出的强度方块。 *)

Definition StrongPromonadUnit : StrongProfHomS (MC := MC) (StrongHomProf MC) P
  := (PromonadUnitN P H;
      promonad_unit_strength MC P H (StrongProf_hasProfStrength P) HS).

(** Multiplication is the same chosen coend mediator and stored strength. *)

(** 乘法为同一选定 coend 中介及所存强度。 *)

Definition StrongPromonadMul : StrongProfHomS (MC := MC) (t P P) P
  := (@PromonadCompN C P H (HC P P);
      @promonad_coend_mul_strength C MC P H
        (StrongProf_hasProfStrength P) HS (HC P P)).

(** Existing unit diagrams and reassociation supply all monoid laws. The
    tensor-oriented associator is the specified inverse of the old path. *)

(** 已有单位图与重结合提供全部幺半群律，张量方向结合子为旧路径的指定逆。 *)

Program Definition StrongPromonadHasMonoidObj : @HasMonoidObj K SM P
  :=
  {|monoid_obj_unit := StrongPromonadUnit
  ; monoid_obj_mul := StrongPromonadMul
  ; isMonoidObj :=
      {|monoid_obj_unit_l := _
      ; monoid_obj_unit_r := _
      ; monoid_obj_assoc := _
      |}
  |}.
Next Obligation.
  change (@HomEq K _ _
    (@comp K _ _ _ StrongPromonadMul
      (tensor_map (IM := HasMonoidal_interchange SM) StrongPromonadUnit (@id K P)))
    (tensor_unitor_l (C := K) P).1).
  transitivity (@comp K _ _ _ StrongPromonadMul
    (@StrongProfCompMap C MC (StrongHomProf MC) P P P
      (HC (StrongHomProf MC) P) (HC P P) StrongPromonadUnit (@id K P))).
  - apply (@comp_proper K); [reflexivity|].
    exact (@strong_prof_monoidal_map C MC HC (StrongHomProf MC) P P P
      StrongPromonadUnit (@id K P)).
  - exact (@promonad_coend_unit_l C P H (HC P P) (HC (StrongHomProf MC) P)).
Qed.
Next Obligation.
  change (@HomEq K _ _
    (@comp K _ _ _ StrongPromonadMul
      (tensor_map (IM := HasMonoidal_interchange SM) (@id K P) StrongPromonadUnit))
    (tensor_unitor_r (C := K) P).1).
  transitivity (@comp K _ _ _ StrongPromonadMul
    (@StrongProfCompMap C MC P P (StrongHomProf MC) P
      (HC P (StrongHomProf MC)) (HC P P) (@id K P) StrongPromonadUnit)).
  - apply (@comp_proper K); [reflexivity|].
    exact (@strong_prof_monoidal_map C MC HC P P (StrongHomProf MC) P
      (@id K P) StrongPromonadUnit).
  - exact (@promonad_coend_unit_r C P H (HC P P) (HC P (StrongHomProf MC))).
Qed.
Next Obligation.
  change (@HomEq K _ _
    (@comp K _ _ _ StrongPromonadMul
      (tensor_map (IM := HasMonoidal_interchange SM) StrongPromonadMul (@id K P)))
    (@comp K _ _ _
      (@comp K _ _ _ StrongPromonadMul
        (tensor_map (IM := HasMonoidal_interchange SM) (@id K P) StrongPromonadMul))
      (tensor_assoc (C := K) P P P).1)).
  pose (b := @StrongProfCompMap C MC (t P P) P P P
    (HC (t P P) P) (HC P P) StrongPromonadMul (@id K P)).
  pose (l := @StrongProfCompMap C MC P P (t P P) P
    (HC P (t P P)) (HC P P) (@id K P) StrongPromonadMul).
  pose (i := @StrongProfAssociator C MC P P P
    (HC P P) (HC P P) (HC P (t P P)) (HC (t P P) P)).
  apply (fst (@iso_move_r K _ _ _ i _ _)).
  transitivity (@comp K _ _ _ (@comp K _ _ _ StrongPromonadMul b) i.1).
  - apply (@comp_proper K); [|reflexivity].
    apply (@comp_proper K); [reflexivity|].
    exact (@strong_prof_monoidal_map C MC HC (t P P) P P P
      StrongPromonadMul (@id K P)).
  - transitivity (@comp K _ _ _ StrongPromonadMul l).
    + symmetry. exact (@promonad_coend_mul_assoc C P H (HC P P)
        (HC P (t P P)) (HC (t P P) P)).
    + symmetry. apply (@comp_proper K); [reflexivity|].
      exact (@strong_prof_monoidal_map C MC HC P P (t P P) P
        (@id K P) StrongPromonadMul).
Qed.

(** A complete monoid object keeps that same strong profunctor as carrier. *)

(** 完整幺半群对象保留该相同强 profunctor 作为载体。 *)

Definition StrongPromonadMonoidObj : @MonoidObj K SM
  := MakeMonoidObj P StrongPromonadHasMonoidObj.

End Assembly.
