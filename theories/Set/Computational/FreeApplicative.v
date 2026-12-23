From Cats Require Export Cat.Day.Free.
From Cats.Set.Computational Require Export LaxApplicative.
From Cats Require Import Cat.Monoidal.Cartesian.
From Cats.Set.Category Require Import
  Core
  Terminal
  Product.

Local Open Scope monoidal_scope.

(** * Free Applicatives by Day Convolution

    Use the common setoid bound and the chosen convolutions of the
    native Day comparison. The sum of Day powers is constructed.
    The extension preserves the original pure and ordered pairing. *)

(** * 通过 Day 卷积构造自由 Applicative

    采用原生 Day 比较的公共广集宇宙界与选定卷积。由此构造 Day 幂的余积。
    延拓保持原来的纯值和有序配对。 *)

Section DayWords.
Universe u.
Let SC := SetCat@{u u _ _}.
Let MC : HasMonoidal SC := CartCat_HasMonoidal.
Local Existing Instance MC.
Context `{HD : !HasDayFamily (tensorF (IM := HasMonoidal_interchange MC))}.
Context (F : Fct SC SC).

Definition FreeA : Applicative SC := SetLaxA (FreeLax F).

Definition free_applicative_inj : F ⇒ FreeA := free_lax_inj F.

(** Pure preservation follows from the lax unit on native setoids.
    Transfer the same interpreter and its uniqueness proof. *)

(** 在原生广集上，纯值保持性由 lax 单位导出。沿用原解释器及其唯一性证明。 *)

Definition free_applicative_extend (A : Applicative SC) (f : F ⇒ A)
  : ∃ g : FreeA ⇒ A, is_unique (λ g, is_applicative_hom FreeA A g ∧
      (g ∘Nv free_applicative_inj) ≈N f) g.
Proof.
  pose (h := free_lax_extend F A f).
  exists h.1. refine {|this := _; that := _|}.
  - split; [| exact (snd (this h.2))].
    exact (snd (set_applicative_hom_lax FreeA A h.1) (fst (this h.2))).
  - intros g [H E]. apply (that h.2). split; [| exact E].
    exact (fst (set_applicative_hom_lax FreeA A g) H).
Defined.

End DayWords.
