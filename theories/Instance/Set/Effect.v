From Cats Require Import
  Cat.Monoidal.Transport
  Cat.Monoidal.Cartesian
  Cat.Computational.Arrow.Applicative
  Instance.Set.Core
  Instance.Set.Terminal
  Instance.Set.Product
  Instance.Set.Cartesian
  Instance.Set.DayApplicative
  Instance.Set.KleisliApplicative
  Instance.Set.StaticArrow.

Local Open Scope monoidal_scope.

(** * Effect Comparisons on Monoid Objects

    An Applicative acts on monoids by applying its functor to the
    operations after the lax unit and pairing. Compare these actions
    using the same maps as in the computation models. *)

(** * 幺半群对象上的效应比较

    Applicative 先用 lax 单位与配对，再用函子映射幺半群运算。
    用计算模型中原有的映射比较这些作用。 *)

Section Actions.
Universes u p o.
Let SC := SetCat@{u p _ _}.

Definition ApplicativeMonoidIso (A B : Applicative SC)
    (i : A ≅N B) (H : is_applicative_hom A B i.1)
  : LaxMonoidF A ≅N LaxMonoidF B
  := LaxMonoidIso i (fst (set_applicative_hom_lax A B i.1) H).

(** Dynamic recovery compares bind-induced pairing with Arrow fanout. *)

(** 动态回收比较由绑定导出的配对与 Arrow 扇出。 *)

Definition DynamicMonoidIso {K : Cat@{o u p _ _}} (A : ArrowApply K)
  := ApplicativeMonoidIso (MonadA (ArrowStrongM A)) (ArrowA K A)
       (DynamicApplicativeIso A) (dynamic_applicative_hom A).

End Actions.

(** ** The Kleisli Triangle and Static Recovery

    On the common setoid bound, evaluation at the singleton and the
    direct recovery map agree on each value monoid. *)

(** ** Kleisli 三角与静态回收

    在共同广集宇宙界下，单点处求值与直接回收映射在每个值幺半群上相合。 *)

Section Recovery.
Universe u.
Let SC := SetCat@{u u _ _}.
Context (M : StrongMonad SC).

Definition KleisliMonoidIso
  := ApplicativeMonoidIso (ArrowA (KleisliCat M) (KleisliArrow M))
       (MonadA M) (KleisliApplicativeIso M) (kleisli_applicative_hom M).

Definition RecoveredMonoidIso
  := ApplicativeMonoidIso (MonadA (ArrowStrongM (KleisliArrowApply M)))
       (MonadA M) (KleisliRecoveryNatIso M)
       (kleisli_recovered_applicative_hom M).

Lemma kleisli_monoid_triangle
  : (KleisliMonoidIso.1 ∘Nv
      (DynamicMonoidIso (KleisliArrowApply M)).1) ≈N RecoveredMonoidIso.1.
Proof. intro X. exact (kleisli_applicative_triangle M X). Qed.

Definition StaticMonoidIso (B : Applicative SC)
  := ApplicativeMonoidIso (StaticRecoveredA B) B
       (StaticRecoveryNatIso B) (static_recovery_applicative_hom B).

(** Only the comparison through Day convolution needs a coend family. *)

(** 仅通过 Day 卷积的比较需要余端族。 *)

Let MC : HasMonoidal SC := CartCat_HasMonoidal.
Local Existing Instance MC.
Context `{HD : !HasDayFamily (tensorF (IM := HasMonoidal_interchange MC))}.

Definition DayActionIso (B : Applicative SC)
  := ApplicativeMonoidIso (DayMonoidA (ApplicativeDayMonoid B)) B
       (IdN; nat_id_iso B) (day_applicative_roundtrip_hom B).

End Recovery.
