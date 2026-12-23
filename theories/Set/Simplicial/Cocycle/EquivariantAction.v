From Cats.Set.Simplicial Require Export
  Cocycle.AutomorphismTransport.
From Cats.Set.Simplicial Require Import Cocycle.CoefficientInverses.
From Cats Require Import
  Cat.Functor.Core
  Cat.Natural.

(** * Equivariant Coefficient Actions

    An actual equivalence identifies the original coefficient action with
    the action pulled back along automorphism transport. Keep the supplied
    forward and reverse coefficient maps, not equality of action records. *)

(** * 等变系数作用

    实际等价将原系数作用与沿自同构运输拉回的作用联系起来。保留给定正反
    系数映射，而非要求作用记录相等。 *)

(** ** A Fixed Actual Equivalence

    Work in one model family with independent coefficient and ambient sizes. *)

(** ** 固定实际等价

    在同一模型族内工作，保持系数与环境大小独立。 *)

Section Equivariance.
Universes h e l u p.
Context {M N : Monoid@{h e l}}
  (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  (H : is_cocycle_homotopy_equiv a).
Let G := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Let F : Fct B(G) SetCat@{h e _ _} := CocycleAutActionF M.
Let T : Fct B(G) SetCat@{h e _ _}
  := (CocycleAutActionF N ∘F CocycleAutTransportF a H).

(** The original coefficient map intertwines the two actions. *)

(** 原系数映射交织两个作用。 *)

Local Obligation Tactic := intros.

Program Definition CocycleAutActionTransportN : F ⇒ T
  := MakeNat
    {|nt _ := cocycle_recovered_coefficient_resp a|}
    {|nat_naturality := _|}.
Next Obligation.
  destruct X, Y. intros x. symmetry.
  transitivity (@fmap _ _ (CocycleRecoveredF a) tt tt
    (@fmap _ _ F tt tt f
      (@fmap _ _ (CocycleRecoveredF H.1) tt tt
        (@fmap _ _ (CocycleRecoveredF a) tt tt x)))).
  - exact (cocycle_aut_transport_action a H f
      (@fmap _ _ (CocycleRecoveredF a) tt tt x)).
  - change (@fmap _ _ (CocycleRecoveredF a) tt tt
      (@fmap _ _ F tt tt f
        (@fmap _ _ (CocycleInverseCoefficientF a H) tt tt
          (@fmap _ _ (CocycleRecoveredF a) tt tt x))) ≈S
      @fmap _ _ (CocycleRecoveredF a) tt tt (@fmap _ _ F tt tt f x)).
    apply (@fmap_proper _ _ _ _ (isFct (CocycleRecoveredF a)) tt tt).
    apply (func_proper (@fmap _ _ F tt tt f)).
    exact (cocycle_inverse_coefficient_l a H x).
Qed.

(** The inverse components read the same supplied reverse equivalence. *)

(** 逆分量读取同一给定的反向等价。 *)

Definition cocycle_aut_action_transport_iso : F ≅N T.
Proof.
  exists CocycleAutActionTransportN. intros [].
  exists (cocycle_recovered_coefficient_resp H.1). split.
  - intros x. exact (cocycle_inverse_coefficient_l a H x).
  - intros x. exact (cocycle_inverse_coefficient_r a H x).
Defined.

End Equivariance.
