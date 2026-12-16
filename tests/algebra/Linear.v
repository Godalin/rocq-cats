From Cats Require Import
  Algebra.Linear.Morphism
  Instance.Bool.Field.

Local Open Scope algebra_scope.

Section SeparateSizes.
Universes u e l v p k s t.
Constraint e < u, u < l, l < p, p < v, v < k, k < s, s < t.
Context (R : Ring@{u e l}) (V : LeftModule@{u e l v p k s t} R).
Context (a b : R) (x y : V).

Example scale_rewrite (E : a ≈S b) (H : x ≈S y)
  : a • x ≈S b • y.
Proof. rewrite E, H. reflexivity. Qed.

Example zero_vector : a • (0 : V) ≈S 0.
Proof. apply scale_zero_r. Qed.

Example orbit_computes : (orbit_linear V x).1 a = a • x := eq_refl.

End SeparateSizes.

Section LargerScalars.
Universes u e l v p k s t.
Constraint v < p, p < k, k < u, u < e, e < l, l < s, s < t.
Context (R : Ring@{u e l}) (V : LeftModule@{u e l v p k s t} R).

Example scale_sign (a : R) (x : V) : (- a) • x ≈S - (a • x).
Proof. apply scale_neg_l. Qed.

End LargerScalars.

Section Regular.
Context (K : Field) (V : VectorSpace K) (x y : V).

Example cancel_selected (a : K) (h : nonzero a) (H : a • x ≈S a • y)
  : x ≈S y.
Proof. exact (scale_cancel a h x y H). Qed.

Example eval_computes (f : LinearMapS (SelfSpace K) V)
  : (eval_one_iso V).1 f = f.1 (1 : K)
  := eq_refl.

Example orbit_inverse (a : K)
  : ((eval_one_iso V).2.1 x).1 a = a • x
  := eq_refl.

End Regular.

Example boolean_scale (a : BoolField) (x : SelfSpace BoolField)
  : a • x = andb a x
  := eq_refl.
