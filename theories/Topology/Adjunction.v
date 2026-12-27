From Cats.Topology Require Export Category Upper.
From Cats.Cat.FreeObject Require Export Adjunction.

(** * The Two Adjoints of the Forgetful Functor

    Both universal arrows are identities on points.
    Apply the free object construction to the forgetful functor
    and to its opposite. *)

(** * 遗忘函子的两个伴随

    两个泛箭头在点上都是恒等映射。
    分别对遗忘函子及其反函子应用自由对象构造。 *)

Definition discrete_universal (X : SetC)
  : is_universal_arrow TopForgetF (A := DiscreteSpace X) id_resp.
Proof.
  intros Y f. exists (MakeContMap f (discrete_continuous f)).
  split; [intro x; reflexivity | intros g E; exact E].
Defined.

#[global]
Instance TopForgetF_HasFreeObj
  : HasFreeObj TopForgetF
  := FreeObjOfUniversal TopForgetF DiscreteSpace
    (λ _, id_resp) discrete_universal.

Definition DiscreteF
  : Fct SetCat TopCat
  := FreeFct TopForgetF.

Definition DiscreteAdj
  : DiscreteF ⊣ TopForgetF
  := FreeAdj TopForgetF.

(** A common membership bound accommodates unions over points. *)

(** 隶属见证的共同上界允许以点为指标取并。 *)

Section Indiscrete.
Universes u e m o.
Constraint u <= m.
Let U := TopForgetF@{u e m o _ _ _ _ _ _}.

Definition indiscrete_universal (X : SetC@{u e})
  : is_universal_arrow (U^opF)
      (A := IndiscreteSpace X) id_resp.
Proof.
  intros Y f. exists (MakeContMap f (indiscrete_continuous f)).
  split; [intro x; reflexivity | intros g E; exact E].
Defined.

#[global]
Instance OpTopForgetF_HasFreeObj
  : HasFreeObj (U^opF)
  := FreeObjOfUniversal (U^opF) IndiscreteSpace
    (λ _, id_resp) indiscrete_universal.

Definition IndiscreteF
  : Fct SetCat TopCat
  := (FreeFct (U^opF))^unopF.

Definition IndiscreteAdj
  : U ⊣ IndiscreteF
  := CofreeAdj U.

End Indiscrete.
