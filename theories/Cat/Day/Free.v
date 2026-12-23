From Cats Require Export
  Cat.Day.Comparison
  Cat.Monoidal.Free.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import
  Distribution
  Terminal.
From Cats Require Import Cat.Monoidal.Cartesian.

Local Open Scope monoidal_scope.

(** * Sums of Day Powers

    Work at one setoid bound and fix the coends of the convolution.
    Each kernel is a Hom weight times a pair. Products and coends
    therefore preserve the needed pointwise sums. *)

(** * Day 幂的余积

    固定一个广集界和卷积的余端。每个核都是 Hom 权重与一对值的积。
    因此积与余端保持所需的逐点余积。 *)

Section DaySums.
Universe u.
Context {C : Cat} `{MC : !HasMonoidal C}
  `{HD : !HasDayFamily (tensorF (C := C))}.
Let K := FctCat C (SetCat@{u u _ _}).
Let D : HasMonoidal K := _.
Let T := tensorF (C := C).

Definition day_sum_legs (P : nat → K) (W : K) (i : ∀ n, Hom[K] (P n) W)
  := ∀ X, is_sum (P := λ n, P n X) (W := W X) (λ n, i n X).

Definition day_sum_l (F : K) (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : day_sum_legs P W i)
  : day_sum_legs (λ n, DayF T F (P n)) (DayF T F W)
      (λ n, tensor_map (IM := HasMonoidal_interchange D) id[F] (i n)).
Proof.
  intro X.
  refine (sum_equiv (i := λ n, DayMapN T IdN (i n) X) _ _).
  - intro n. symmetry. exact (day_monoidal_map id[F] (i n) X).
  - refine (coend_sum (λ n, DayKernel T F (P n) X)
      (DayKernel T F W X) (λ n, DayInputN T IdN (i n) X) _
      (λ n, @hasDayCoend C T F (P n) _ X)).
    intros [q [a b]].
    exact (set_sum_l (set_sum_l (S b) (F a)) (DayHomF T X q)).
Defined.

Definition day_sum_r (G : K) (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : day_sum_legs P W i)
  : day_sum_legs (λ n, DayF T (P n) G) (DayF T W G)
      (λ n, tensor_map (IM := HasMonoidal_interchange D) (i n) id[G]).
Proof.
  intro X.
  refine (sum_equiv (i := λ n, DayMapN T (i n) IdN X) _ _).
  - intro n. symmetry. exact (day_monoidal_map (i n) id[G] X).
  - refine (coend_sum (λ n, DayKernel T (P n) G X)
      (DayKernel T W G X) (λ n, DayInputN T (i n) IdN X) _
      (λ n, @hasDayCoend C T (P n) G _ X)).
    intros [q [a b]].
    exact (set_sum_l (set_sum_r (S a) (G b)) (DayHomF T X q)).
Defined.

(** The coproduct is computed on each value of the input functor. *)

(** 在输入函子的每个值上计算余积。 *)

Definition DayWords (F : K) : @HasWordSum K D F.
Proof.
  pose (P := @TensorPower K D F).
  pose (W := SetSumF P).
  pose (i := SetSumInjN P).
  pose (S := set_sum_components P).
  pose (SL := day_sum_l F P W i S).
  pose (SR := day_sum_r W P W i S).
  refine {|words := W
          ; word_inj := i
          ; word_sum := pointwise_sum P W i S
          ; word_sum_l := pointwise_sum _ _ _ SL
          ; word_sum_r := pointwise_sum _ _ _ SR
          ; word_sum_lr := pointwise_sum _ _ _ (day_sum_r W _ _ _ SL)
          ; word_sum_rr := pointwise_sum _ _ _ (day_sum_r W _ _ _ SR)
          |}.
Defined.

(** Every single operation into a lax monoidal functor has a unique
    monoidal extension. This applies to small domains even when no
    self-indexing Day construction is available on all setoids. *)

(** 到 lax 幺半函子的单步操作具有唯一幺半延拓。即使全部广集上的自索引
    Day 构造不可用，该结论仍适用于小定义域。 *)

Context (F : K).
Let HS := DayWords F.
Local Existing Instance HS.

Definition FreeLax : LaxMonoidalFct C (SetCat@{u u _ _})
  := DayMonoidLax (FreeMonoidObj F).

Definition free_lax_inj : F ⇒ FreeLax := word_single F.

Context (L : LaxMonoidalFct C (SetCat@{u u _ _})).

Lemma free_lax_hom (g : FreeLax ⇒ L)
  : is_lax_monoidal_hom FreeLax L g ↔
      is_monoid_hom (FreeMonoidObj F) (LaxDayMonoid L) g.
Proof.
  pose proof (lax_day_monoid_hom FreeLax L g) as E.
  split.
  - intros H. destruct (fst E H) as [Hu Hm]. split.
    + rewrite <- (day_monoid_unit_roundtrip (FreeMonoidObj F)). exact Hu.
    + rewrite <- (day_monoid_mul_roundtrip (FreeMonoidObj F)). exact Hm.
  - intros [Hu Hm]. apply (snd E). split.
    + unfold FreeLax. rewrite day_monoid_unit_roundtrip. exact Hu.
    + unfold FreeLax. rewrite day_monoid_mul_roundtrip. exact Hm.
Qed.

Definition free_lax_extend (f : F ⇒ L)
  : ∃ g : FreeLax ⇒ L, is_unique (λ g, is_lax_monoidal_hom FreeLax L g ∧
      (g ∘Nv free_lax_inj) ≈N f) g
  := word_extension (LaxDayMonoid L) (is_lax_monoidal_hom FreeLax L)
       free_lax_hom f.

End DaySums.
