From Cats Require Export Cat.Coend.Coproduct.
From Cats.Set.Category Require Export
  Core
  Product.
From Cats Require Import Cat.Product.Core.
From Cats.Set.Category Require Import
  Colimit
  Exponential.
From Cats.Set Require Export
  IndexedSum.

(** * Setoid Sums in Convolution Kernels

    Products with a fixed setoid preserve indexed sums on either
    side. The curried mediator uses pointwise equality. *)

(** * 卷积核中的广集余积

    与固定广集的积在两侧都保持指标余积。柯里化的中介使用逐点相等。 *)

Section Distribution.
Universe u.
Let D := SetCat@{u u _ _}.
Context {I : Type} {P : I → D} {W : D}
  {i : ∀ n, Hom[D] (P n) W} (S : is_sum (P := P) i).

Definition set_sum_r (Y : D)
  : is_sum (C := D) (P := λ n, P n ×S Y) (W := W ×S Y)
      (λ n, i n × id[Y]).
Proof.
  intros B f. pose (h := S (Y →S B) (λ n, curry_resp (f n))).
  pose (a := (h.1 × id[Y])%hom).
  exists (eval_resp ∘r a).
  refine {|this := _; that := _|}.
  - intros n [x y]. exact (this h.2 n x y).
  - intros g E [x y].
    exact (that h.2 (curry_resp g) (λ n z t, E n (z,t)) x y).
Defined.

Definition set_sum_l (Y : D)
  : is_sum (C := D) (P := λ n, Y ×S P n) (W := Y ×S W)
      (λ n, id[Y] × i n).
Proof.
  intros B f.
  pose (h := S (Y →S B) (λ n, curry_resp (f n ∘ ⟨π2, π1⟩))).
  pose (a := (⟨h.1 ∘ π2, π1⟩ : Hom[D] (Y × W) ((Y →S B) × Y))).
  exists (eval_resp ∘r a).
  refine {|this := _; that := _|}.
  - intros n [y x]. exact (this h.2 n x y).
  - intros g E [y x].
    exact (that h.2 (curry_resp (g ∘ ⟨π2, π1⟩))
      (λ n z t, E n (t,z)) x y).
Defined.

End Distribution.

(** ** Sums of Setoid-Valued Functors

    A common upper bound on carrier and equality sizes suffices for the
    generated equality. A map acts inside the selected summand. *)

(** ** 广集值函子的余积

    载体和相等的公共上界足以容纳生成相等。映射在选定的分支内作用。 *)

Section Families.
Universes u p.
Context {C : Cat} (P : nat → Fct C (SetCat@{u p _ _})).

Let H (X : C) := SetCat_IndexedCoproductColimit
  (DiscreteF (λ n, P n X)).

Definition SetSumF := SumF P H.
Definition SetSumInjN := SumInjN P H.
Definition set_sum_components := sum_fct_components P H.

End Families.
