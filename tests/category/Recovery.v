From Cats Require Import
  Cat.Computational.Arrow.Dynamic
  Cat.Monoidal.Transport
  Data.Bool.Group.
From Cats.Set.Computational Require Import Effect.
From Cats.Set.Category Require Import
  Cartesian
  Core.
From Cats.Set.Computational Require Import KleisliApplicative.
From Cats.Set.Category Require Import Product.
From Cats.Set.Computational Require Import
  Reader
  StaticArrow.
From Cats.Set.Category Require Import Terminal.
From Cats.Set Require Import
  Constant.

Local Open Scope computation_scope.

(** The static inverse turns a reader into a computation producing
    a constant function. Both directions must keep the environment. *)

Section StaticReader.
Let B := ReaderA BoolS.

Example static_inverse_computes (r : B BoolS) (e : bool)
  : ((StaticRecoveryNatIso B).2 BoolS).1 r tt e tt = r e
  := eq_refl.

Example static_reader_round_trip (r : B BoolS) (e : bool)
  : (StaticRecoveryNatIso B).1 BoolS (StaticRecoveryInvN B BoolS r) e
    = r e
  := eq_refl.

Example static_arrow_round_trip
    (f : StaticRecoveredA B BoolS) (e : bool)
  : StaticRecoveryInvN B BoolS (StaticRecoveryN B BoolS f) tt e tt
    = f tt e tt
  := eq_refl.

End StaticReader.

(** A proof through the shared Applicative comparison alone would
    identify the original and recovered packaging levels [a] and [b].
    The individual operation laws must still accept distinct levels. *)

Section StaticLevels.
Universes u o a b.
Constraint u < o, o < a, a < b.
Context (B : Applicative@{u a a o o u u o u} (SetCat@{u u o u}))
  (X Y Z : SetC@{u u}) (h : X ×S Y →r Z).

Definition forward_pair := static_recovery_pair@{u o a b} B X Y.
Definition backward_pair
  := static_recovery_inverse_pair@{u o a b} B X Y.
Definition forward_lift := static_recovery_lift2@{u o a b} B h.
Definition backward_lift := static_recovery_inverse_lift2@{u o a b} B h.
Definition backward_pure
  := static_recovery_inverse_pure@{u o a u b} B X.

End StaticLevels.

(** Project through the isomorphism in the Monad category. The maps
    must compute even when the proofs of the Monad laws are opaque. *)

Section Kleisli.
Universe u.
Context (M : StrongMonad (SetCat@{u u _ _})) (X : SetC@{u u}).

Let i := KleisliRecoveryIso M.

Example kleisli_forward_computes (f : KleisliRecoveredM M X)
  : i.1.1 X f = f tt := eq_refl.

Example kleisli_backward_computes (m : M X)
  : i.2.1.1 X m tt = m := eq_refl.

Example kleisli_arrow_round_trip (f : KleisliRecoveredM M X)
  : i.2.1.1 X (i.1.1 X f) tt = f tt := eq_refl.

Example kleisli_applicative_round_trip (m : M X)
  : KleisliApplicativeN M X (((KleisliRecoveryNatIso M).2 X).1 m)
    = m
  := eq_refl.

Example kleisli_monoid_computes (V : MonoidObj (SetCat@{u u _ _}))
    (f : KleisliRecoveredM M V)
  : ((RecoveredMonoidIso M).1 V).1 f = f tt := eq_refl.

End Kleisli.

(** Naming and evaluation already compute at distinct object, Hom
    and equality levels, before Kleisli application is available. *)

Section DynamicLevels.
Universes o u p.
Constraint p < u, u < o.
Context {K : Cat@{o u p _ _}} (A : ArrowApply K)
  (X Y : SetC@{u p}).

Example naming_computes (f : Hom (A X) (A Y)) (x : X)
  : fmap (DynamicNamingF A) (X := X) (Y := Y) f x
    = f ∘ arr[A; const[UnitS] x]
  := eq_refl.

Example evaluation_computes (g : X →r ArrowGlobalF A Y)
  : fmap (DynamicEvaluationF A) (X := X) (Y := Y) g
    = arrow_dynamic_eval A g
  := eq_refl.

Example comparison_computes
  : (DynamicEvaluationNamingIso A).1 X = id[A X] := eq_refl.

Example dynamic_monoid_computes (V : MonoidObj (SetCat@{u p _ _}))
    (f : ArrowGlobalF A V)
  : ((DynamicMonoidIso A).1 V).1 f = f := eq_refl.

End DynamicLevels.

(** The context law uses both the original and the reconstructed
    Arrow. Inferring the wrong context action in its proof can
    identify two pairs of auxiliary levels across these Arrows. *)

Section ContextLevels.
Universes o u p a b.
Constraint p < u, u < o, o < a, a < b.
Context {K : Cat@{o u p u u}}
  (A : ArrowApply@{o u p u u a o a u} K)
  (X Y Z : SetC@{u p}).

Definition independent_contexts
  := dynamic_evaluation_context@{o u p u u a o a u b a b u u u}
       A (X := X) (Y := Y) Z.

End ContextLevels.
