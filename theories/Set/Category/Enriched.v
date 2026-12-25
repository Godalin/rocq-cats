From Cats Require Export Cat.Enriched.Underlying.
From Cats Require Import Cat.Monoidal.Cartesian Cat.CatCat.
From Cats.Set Require Import Constant.
From Cats.Set.Category Require Import Core Terminal Product.

(** * Enrichment over Setoids

    The original hom-setoids serve as hom objects. The unit
    picks out the identity, and composition acts on pairs. *)

(** * 广集上的富集

    取原来的态射广集为 Hom 对象。
    单位选出恒等态射，复合直接作用于态射对。 *)

#[program]
Definition SetEnrichment (C : Cat)
  : EnrichedCat SetCat
  := MakeEnrichedCat C
    {|enriched_hom := HomSet
    ; enriched_id X := const[UnitS] id[X]
    ; enriched_comp X Y Z :=
      MakeFunS_resp {|resp_func p := fst p ∘ snd p|}
    ; enriched_unit_l := _
    ; enriched_unit_r := _
    ; enriched_assoc := _
    |}.
Next Obligation.
  intros [g f] [g' f'] [E H]. apply comp_proper; assumption.
Qed.
Next Obligation. intros [u f]. exact (comp_id_l f). Qed.
Next Obligation. intros [f u]. exact (comp_id_r f). Qed.
Next Obligation. intros [[h g] f]. exact (comp_assoc h g f). Qed.

(** ** Recovering Ordinary Arrows

    A point of a hom-setoid is a respectful map from [UnitS].
    Evaluation at [tt] and the constant map are inverse up to
    pointwise equality. *)

(** ** 恢复普通态射

    态射广集的点是从 [UnitS] 出发的保相等映射。
    在 [tt] 处求值与构造常值映射在逐点相等下互逆。 *)

Section SetPoints.
Context (C : Cat).
Let D := UnderlyingCat (SetEnrichment C).

#[program]
Definition SetPointF
  : Fct C D
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := const[UnitS] f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E u. exact E. Qed.
Next Obligation. intro u. reflexivity. Qed.
Next Obligation. intro u. reflexivity. Qed.

#[program]
Definition SetEvalF
  : Fct D C
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := f tt
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact (E tt). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

#[program]
Definition SetPointEvalN
  : SetEvalF ∘F SetPointF ⇒ @IdF C
  := MakeNat {|nt X := id[X]|} {|nat_naturality := _|}.
Next Obligation.
  rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

#[program]
Definition SetEvalPointN
  : SetPointF ∘F SetEvalF ⇒ @IdF D
  := MakeNat {|nt X := id[X]|} {|nat_naturality := _|}.
Next Obligation.
  intros []. rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

(** The comparison is the identity on objects in both directions. *)

(** 两个方向的比较在对象上均为恒等。 *)

Definition SetPointEvalIso
  : SetEvalF ∘F SetPointF ≅N @IdF C.
Proof.
  exists SetPointEvalN. intro X.
  exists id[X]. split; apply comp_id_l.
Defined.

Definition SetEvalPointIso
  : SetPointF ∘F SetEvalF ≅N @IdF D.
Proof.
  exists SetEvalPointN. intro X.
  exists id[X]. split; apply comp_id_l.
Defined.

End SetPoints.

(** Packaging both categories in a single [CatCat] requires
    a common hom and equality bound. The natural isomorphisms
    above also apply at distinct levels. *)

(** 在同一个 [CatCat] 中打包两个范畴时，态射及其相等需要共同的宇宙界。
    上述自然同构也可用于层级不同的情形。 *)

Definition SetEnrichment_equiv (C : Cat)
  : C ≃C UnderlyingCat (SetEnrichment C)
  := (SetPointF C; (SetEvalF C;
      (SetPointEvalIso C, SetEvalPointIso C))).
