From Cats Require Import
  Cat.Computational.Arrow.Dynamic
  Cat.Computational.Arrow.Static
  Data.Bool.Group.
From Cats.Set.Computational Require Import Arrow.
From Cats.Set.Category Require Import
  CCC
  Core.
From Cats.Set.Computational Require Import KleisliRecovery.
From Cats.Set.Category Require Import
  Monoid
  Product.
From Cats.Set.Computational Require Import
  Reader
  State
  StaticArrow.
From Cats.Set.Category Require Import WellPointed.
From Cats.Set Require Import
  Constant.

Local Open Scope monoidal_scope.

Local Existing Instance ReaderStrongM_IsCommMonad.

(** Keep the environment, its equality and the ambient
    setoids at distinct levels throughout the comparison
    and the Kleisli construction. *)

Section Levels.
Universes e r p u.
Constraint e < r, r < p, p < u.
Context (R : SetC@{r e}) (X Y : SetC@{u p}).

Let M : StrongMonad (SetCat@{u p _ _}) := ReaderStrongM R.

Example reader_pair_agrees
  : monad_pair M (X := X) (Y := Y) ≈ φ₂[ReaderA R; X; Y]
  := reader_monad_pair R X Y.

Example reader_exchange : IsCommApplicative (MonadA M)
  := MonadA_IsCommApplicative M.

Example reader_symmetric : SymMonoidalCat
  := KleisliSymMonoidalCat M.

Example indistinguishable_states (h : ∀ s t : R, s ≈S t)
  : IsCommMonad (C := SetCat@{u p _ _}) (StateStrongM R)
  := StateStrongM_IsCommMonad R h.

End Levels.

(** The packed tensor still executes both
    readers on the same environment. *)

Definition ReaderKleisli : SymMonoidalCat
  := KleisliSymMonoidalCat (ReaderStrongM BoolS).

Definition read_env : Hom[ReaderKleisli] UnitS BoolS
  := const[UnitS] id_resp.

Example shared_environment (b : bool)
  : (read_env ⊗ read_env) (tt, tt) b = (b, b)
  := eq_refl.

(** Two distinguishable writes refute all three forms of commutativity. *)

Local Definition write (b : bool) := state_put (R := BoolS) b.

Example write_left_then_right
  : monad_pair (StateStrongM BoolS)
      (write false, write true) false = ((tt, tt), true)
  := eq_refl.

Example write_right_then_left
  : monad_pair_rev (StateStrongM BoolS)
      (write false, write true) false = ((tt, tt), false)
  := eq_refl.

Example state_not_comm (H : IsCommMonad (StateStrongM BoolS)) : False.
Proof.
  pose proof (state_comm_eq (R := BoolS) false true) as E.
  discriminate E.
Qed.

Example state_applicative_not_comm
    (H : IsCommApplicative (StateA BoolS))
  : False
  := state_not_comm (MonadA_IsCommMonad (StateStrongM BoolS)).

Example state_no_interchange
    (H : @IsMagmoidal _ (ArrowHasBinoidal (StateArrow BoolS)))
  : False
  := state_not_comm (KleisliArrow_IsCommMonad (StateStrongM BoolS)).

(** Static interchange transports the original Reader pairing, with no
    need to choose a monad. Taking global computations preserves it. *)

Section Static.
Local Existing Instance SetCat_HasCC.
Local Existing Instance SetCat_IsWellPointed.

Definition ReaderStatic := StaticArrow (ReaderA BoolS).

Local Instance reader_interchange
  : @IsMagmoidal _ (ArrowHasBinoidal ReaderStatic)
  := StaticArrow_IsMagmoidal (ReaderA BoolS)
       (H := ReaderA_IsCommApplicative BoolS).

Example static_reader_symmetric : SymMonoidalCat
  := ArrowSymMonoidal ReaderStatic.

Example recovered_reader_comm
  : IsCommApplicative (ArrowA _ ReaderStatic)
  := ArrowA_IsCommApplicative _ ReaderStatic.

(** On setoids the converse detects the same two
    conflicting writes even though a static computation
    selects its effects before seeing its input. *)

Example static_state_no_interchange
    (H : @IsMagmoidal _ (ArrowHasBinoidal (StaticArrow (StateA BoolS))))
  : False
  := state_applicative_not_comm
       (StaticArrow_IsCommApplicative (StateA BoolS)).

End Static.

(** Dynamic recovery must work before specializing to the common
    universe needed to treat native Kleisli arrows as input values. *)

Section DynamicLevels.
Universes o u p.
Constraint p < u, u < o.
Context {K : Cat@{o u p _ _}} (AA : ArrowApply K).

Example dynamic_exchange (H : IsCommApplicative (ArrowA K AA))
  : IsCommMonad (ArrowStrongM AA)
  := fst (dynamic_interchange_iff AA) (ArrowApply_IsMagmoidal AA).

Example dynamic_symmetric (H : IsCommMonad (ArrowStrongM AA))
  : SymMonoidalCat
  := ArrowSymMonoidal AA (H := snd (dynamic_interchange_iff AA) H).

End DynamicLevels.

(** The two recovery routes preserve the reader's exchange law and
    reflect the state counterexample. *)

Example dynamic_reader_comm
  : IsCommMonad (ArrowStrongM (KleisliArrowApply (ReaderStrongM BoolS)))
  := snd (kleisli_recovery_comm (ReaderStrongM BoolS))
       (ReaderStrongM_IsCommMonad BoolS).

Example dynamic_state_not_comm
    (H : IsCommMonad (ArrowStrongM (StateArrowApply BoolS)))
  : False
  := state_not_comm
       (fst (kleisli_recovery_comm (StateStrongM BoolS)) H).

Example static_recovered_state_not_comm
    (H : IsCommApplicative (StaticRecoveredA (StateA BoolS)))
  : False
  := state_applicative_not_comm
       (fst (static_recovery_comm (StateA BoolS)) H).
