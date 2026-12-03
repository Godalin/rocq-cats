From Stdlib Require Import Arith.PeanoNat.
From Cats Require Import Cat.Iteration.
Section NativeAndRewrite.
Context {C : Cat} {X Y : C} (a a' : Hom X X) (b : Hom Y Y)
  (h : Hom X Y) (E : a ≈ a') (K : h ∘ a ≈ b ∘ h) (n : nat).
Example native_zero : EndIterate a 0 = id[X].
Proof. reflexivity. Qed.
Example native_successor : EndIterate a (S n) = a ∘ EndIterate a n.
Proof. reflexivity. Qed.
Example actual_setoid_rewrite : EndIterate a n ≈ EndIterate a' n.
Proof. setoid_rewrite E. reflexivity. Qed.
Example different_endpoints : h ∘ EndIterate a n ≈ EndIterate b n ∘ h.
Proof. exact (end_iterate_intertwine a b h K n). Qed.
End NativeAndRewrite.
Section LowEquality.
Universes o h e. Constraint e < h.
Context (C : Cat@{o h e _ _}) (X Y : C) (a : Hom X X) (b : Hom Y Y)
  (f : Hom X Y) (E : f ∘ a ≈ b ∘ f).
Definition strict_low := end_iterate_intertwine a b f E.
End LowEquality.
Section HighEquality.
Universes o h e. Constraint h < e.
Context (C : Cat@{o h e _ _}) (X Y : C) (a : Hom X X) (b : Hom Y Y)
  (f : Hom X Y) (E : f ∘ a ≈ b ∘ f).
Definition strict_high := end_iterate_intertwine a b f E.
End HighEquality.
