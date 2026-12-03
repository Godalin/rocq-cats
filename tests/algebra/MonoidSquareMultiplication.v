From Cats Require Import Algebra.Monoid.SquareMultiplication
 Cat.Core Cat.Product.Core Cat.Functor.Core.
Local Open Scope algebra_scope.
Section GivenMonoid.
Context (M : Monoid) (HC : IsCommMagma M).
Let P := EndMonoid (B(M) ×C B(M)) (tt,tt).
Let F := @MonoidSquareMulF M HC.
Example native_objects : F tt = tt.
Proof. reflexivity. Qed.
Example native_multiplication (x y : M) : @fmap _ _ F tt tt (x,y) = x ⋅ y.
Proof. reflexivity. Qed.
Example native_unit : @fmap _ _ F tt tt (1,1) = (1 : M) ⋅ 1.
Proof. reflexivity. Qed.
Example actual_rewrite (x y : P) (E : x ≈S y)
 : @fmap _ _ F tt tt x ≈S @fmap _ _ F tt tt y.
Proof. setoid_rewrite E. reflexivity. Qed.
Example given_component_equalities (x x' y y' : M) (E : x ≈S x') (K : y ≈S y')
 : @fmap _ _ F tt tt (x,y) ≈S @fmap _ _ F tt tt (x',y').
Proof. apply (@fmap_proper _ _ _ _ (isFct F) tt tt). split; assumption. Qed.
End GivenMonoid.
Section LowEquality.
Universes h e l. Constraint e < h, h < l.
Context (M : Monoid@{h e l}) (HC : IsCommMagma M).
Definition strict_low := @MonoidSquareMulF M HC.
Example strict_low_native (x y : M) : @fmap _ _ strict_low tt tt (x,y) = x ⋅ y.
Proof. reflexivity. Qed.
End LowEquality.
Section HighEquality.
Universes h e l. Constraint h < e, e < l.
Context (M : Monoid@{h e l}) (HC : IsCommMagma M).
Definition strict_high := @MonoidSquareMulF M HC.
Example strict_high_native (x y : M) : @fmap _ _ strict_high tt tt (x,y) = x ⋅ y.
Proof. reflexivity. Qed.
End HighEquality.
