From Cats Require Import
  Cat.Monad.Free
  Cat.Monoidal.Cartesian
  Cat.Profunctor.Promonad.Free
  Cat.Profunctor.Promonad.RoundTrip
  Data.Bool.Group.
From Cats.Set.Category Require Import
  Colimit
  Core
  Day.
From Cats.Set.Computational Require Import FreeApplicative.
From Cats.Set.Category Require Import
  Product
  Terminal.
From Cats.Set.Computational Require Import
  State
  Writer.
From CatsTests.profunctor Require Import
  StrongCoherence.

Local Open Scope monad_scope.
Local Open Scope monoidal_scope.

(** The free monad on the identity counts ticks. Interpret one tick by
    flipping the state. Neither the length nor the state is proof data. *)

Module Tick.
Definition C := SetCat@{Set Set _ _}.
Definition F : Fct C C := IdF.
Definition sums : preserves_sums F := λ P W i S, S.
Local Instance HS : @HasWordSum (FctCat C C) (EndofctMonoidal C) F
  := IterateWords F sums (λ P, SetCat_IndexedCoproductColimit (DiscreteF P)).

Definition ticks : Monad C := FreeM F.
Definition M : Monad C := StateM BoolS.

Program Definition flip : F ⇒ M
  := MakeNat
    {|nt X := MakeFunS_resp
      {|resp_func x :=
        MakeFunS_resp {|resp_func s := (x, negb s)|}|}|}
    {|nat_naturality := _|}.
Next Obligation. intros s t E. split; [reflexivity | now destruct E]. Qed.
Next Obligation. intros x y E s. split; [exact E | reflexivity]. Qed.
Next Obligation. intros x s. split; reflexivity. Qed.

Definition run : ticks ⇒ M := (free_monad_extend F M flip).1.

Definition tick (n : nat) := @word_inj (FctCat C C) (EndofctMonoidal C) F HS n.

Example one_tick : free_monad_inj F BoolS true = tick 1 BoolS true
  := eq_refl.

Example nil : η[ticks] BoolS true = tick 0 BoolS true := eq_refl.

Example append : μ[ticks] BoolS (tick 2 (ticks BoolS) (tick 1 BoolS true))
  = tick 3 BoolS true := eq_refl.

Example run_twice : run BoolS (tick 2 BoolS true) false = (true, false)
  := eq_refl.
Example run_thrice : run BoolS (tick 3 BoolS true) false = (true, true)
  := eq_refl.

End Tick.

(** This native free Applicative needs no convolution hypothesis.
    Interpreting the two letters as writes detects reversed pairing. *)

Module Log.
Definition C := SetCat@{Set Set _ _}.
Definition W : Applicative C := FreeWriterA BoolS.
Definition A : Applicative C := StateA BoolS.

Program Definition write : ProductLF BoolS ⇒ A
  := MakeNat
    {|nt X := MakeFunS_resp
      {|resp_func '(b,x) :=
        MakeFunS_resp {|resp_func _ := (x,b)|}|}|}
    {|nat_naturality := _|}.
Next Obligation. intros s t E. reflexivity. Qed.
Next Obligation. intros [b x] [c y] [H E] s. split; assumption. Qed.
Next Obligation. intros [b x] s. reflexivity. Qed.

Definition run : W ⇒ A := (free_writer_extend BoolS A write).1.
Definition letter (b : bool) := free_writer_inj BoolS UnitS (b,tt).
Definition pair (b c : bool)
  := φ₂[W; UnitS; UnitS] (letter b, letter c).

Example forward : run _ (pair true false) true = ((tt,tt),false)
  := eq_refl.

Example backward : run _ (pair false true) false = ((tt,tt),true)
  := eq_refl.

End Log.

(** The two convolution models have actual generated coends on a small
    base. No self-indexed family for the entire SetCat is postulated. *)

Module Small.
Module S := SmallModel.
Local Existing Instance S.MC.
Local Instance HD : HasDayFamily (tensorF (C := S.C))
  := SetCat_DayFamily S.C (tensorF (C := S.C)).

Definition F := ConstF S.C (C := SetCat@{Set Set _ _}) BoolS.
Definition L := FreeLax F.
Definition letters := free_lax_inj F.
Definition fold := (free_lax_extend F L letters).1.

Example day_letter : (letters tt true).1 = 1%nat := eq_refl.
Example day_interpret : (fold tt (letters tt true)).1 = 1%nat := eq_refl.

Definition A := PathArrow S.MC S.HC S.A.
Local Instance SM : HasMonoidal (@StrongProfCat S.C S.MC)
  := StrongProfMonoidal S.MC S.HC.
Local Instance HS : @HasWordSum _ SM S.A := StrongProfWords S.MC S.HC S.A.
Definition step := free_arrow_inj S.MC S.HC S.A.

Example arrow_letter : (step.1 (tt,tt) true).1 = 1%nat := eq_refl.

Definition interpret
  := (free_arrow_extend S.MC S.HC S.A (words S.A)
        (FreeArrowOps S.MC S.HC S.A) (FreeArrowStrength S.MC S.HC S.A)
        step).1.

Example arrow_interpret
  : (interpret.1 (tt,tt) (step.1 (tt,tt) true)).1 = 1%nat := eq_refl.

(** Pass the same letter through the actual Arrow target. The indexed
    Hom comparison adds a lift, which must still compute away. *)

Definition lift_path
  : StrongProfHomS (MC := S.MC) (words S.A) (ArrowTarget S.MC A)
  := (PromonadReturnRaiseN _ (FreeArrowOps S.MC S.HC S.A);
      promonad_return_raise_strength S.MC _ _ _
        (FreeArrowStrength S.MC S.HC S.A)).

Definition handle
  := (free_arrow_handler S.MC S.HC S.A A
        (strong_prof_comp lift_path step)).1.

Example handled_letter
  : (lower (handle.1 (tt,tt) (step.1 (tt,tt) true))).1 = 1%nat
  := eq_refl.

End Small.

(** A native Day family is an explicit input at the common bound. *)

Section Native.
Universe u.
Let SC := SetCat@{u u _ _}.
Let MC : HasMonoidal SC := CartCat_HasMonoidal.
Local Existing Instance MC.
Context `{HD : !HasDayFamily (tensorF (IM := HasMonoidal_interchange MC))}.
Context (F : Fct SC SC).

Example native_letter (X : SC) (x : F X)
  : (free_applicative_inj F X x).1 = 1%nat := eq_refl.

End Native.
