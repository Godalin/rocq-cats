From Cats Require Import
  Cat.Computational.Arrow.Commutative
  Cat.Computational.Arrow.Static
  Instance.Bool.Group
  Instance.Set.Arrow
  Instance.Set.CCC
  Instance.Set.Core
  Instance.Set.Monoid
  Instance.Set.Product
  Instance.Set.Reader
  Instance.Set.State
  Instance.Set.WellPointed.
From Cats.Set Require Import
  Constant.

Local Open Scope monoidal_scope.

(** Keep the environment, its equality and the ambient setoids at distinct
    levels throughout the comparison and the Kleisli construction. *)

Section Levels.
Universes e r p u.
Constraint e < r, r < p, p < u.
Context (R : SetC@{r e}) (X Y : SetC@{u p}).

Let M : StrongMonad (SetCat@{u p _ _}) := ReaderStrongM R.
Let H : IsCommMonad M := ReaderStrongM_IsCommMonad R.

Example reader_pair_agrees
  : monad_pair M (X := X) (Y := Y) ≈ φ₂[ReaderA R; X; Y]
  := reader_monad_pair R X Y.

Example reader_exchange : IsCommApplicative (MonadA M)
  := MonadA_IsCommApplicative M (H := H).

Example reader_symmetric : SymMonoidalCat
  := KleisliSymMonoidalCat M (H := H).

Example indistinguishable_states (h : ∀ s t : R, s ≈S t)
  : IsCommMonad (C := SetCat@{u p _ _}) (StateStrongM R)
  := StateStrongM_IsCommMonad R h.

End Levels.

(** The packed tensor still executes both readers on the same environment. *)

Definition ReaderKleisli : SymMonoidalCat
  := KleisliSymMonoidalCat (ReaderStrongM BoolS)
       (H := ReaderStrongM_IsCommMonad BoolS).

Definition read_env : Hom[ReaderKleisli] UnitS BoolS
  := const_resp UnitS (Y := BoolS →S BoolS) id_resp.

Example shared_environment (b : bool)
  : (read_env ⊗ read_env) (tt, tt) b = (b, b)
  := eq_refl.

(** Two distinguishable writes refute all three forms of commutativity. *)

Local Definition write (b : bool) := state_put (R := BoolS) b.

Example write_left_then_right
  : monad_pair (StateStrongM BoolS) (X := UnitS) (Y := UnitS)
      (write false, write true) false = ((tt, tt), true)
  := eq_refl.

Example write_right_then_left
  : monad_pair_rev (StateStrongM BoolS) (X := UnitS) (Y := UnitS)
      (write false, write true) false = ((tt, tt), false)
  := eq_refl.

Example state_not_comm (H : IsCommMonad (StateStrongM BoolS)) : False.
Proof.
  pose proof (state_comm_eq (H := H) false true) as E. discriminate E.
Qed.

Example state_applicative_not_comm (H : IsCommApplicative (StateA BoolS))
  : False
  := state_not_comm (MonadA_IsCommMonad (StateStrongM BoolS) (H := H)).

Example state_no_interchange
    (H : @IsMagmoidal _ (ArrowHasBinoidal (StateArrow BoolS)))
  : False
  := state_not_comm (KleisliArrow_IsCommMonad (StateStrongM BoolS) (H := H)).

(** Static interchange transports the original Reader pairing, with no
    need to choose a monad. Taking global computations preserves it. *)

Definition ReaderStatic := StaticArrow (CC := SetCat_HasCC) (ReaderA BoolS).

Local Definition reader_interchange
  : @IsMagmoidal _ (ArrowHasBinoidal ReaderStatic)
  := StaticArrow_IsMagmoidal (CC := SetCat_HasCC) (ReaderA BoolS)
       (H := ReaderA_IsCommApplicative BoolS).

Example static_reader_symmetric : SymMonoidalCat
  := ArrowSymMonoidal ReaderStatic (H := reader_interchange).

Example recovered_reader_comm : IsCommApplicative (ArrowA _ ReaderStatic)
  := ArrowA_IsCommApplicative _ ReaderStatic (H := reader_interchange).

(** On setoids the converse detects the same two conflicting writes even
    though a static computation selects its effects before seeing its input. *)

Example static_state_no_interchange
    (H : @IsMagmoidal _
      (ArrowHasBinoidal (StaticArrow (CC := SetCat_HasCC) (StateA BoolS))))
  : False
  := state_applicative_not_comm
       (StaticArrow_IsCommApplicative (CC := SetCat_HasCC) (StateA BoolS)
         (H := H) (P := SetCat_IsWellPointed)).
