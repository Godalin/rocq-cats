From Cats Require Import
  Algebra.Group.Shear
  Algebra.Monoid.Category
  Cat.Core
  Cat.Functor.Core
  Cat.Product.Core.

Local Open Scope algebra_scope.

Section IndependentSizes.
Universes h e l.
Constraint e < h, h < l.
Context (G : Group@{h e l})
  `{HC : !IsCommMagma G}.
Let P := EndMonoid (B(G) ×C B(G)) (tt, tt).

Definition Forward
  := CommMonoidShearF G.

Definition Reverse
  := CommGroupShearInvF G.

Definition left_inverse
  := comm_group_shear_l G.

Definition right_inverse
  := comm_group_shear_r G.

Example native_inverse (a b : G)
  : @fmap _ _ Reverse tt tt (a, b) = (a ⋅ b⁻¹, b).
Proof. reflexivity. Qed.

Example inverse_rewrites (a b c d : G)
    (E : a ≈S c) (F : b ≈S d)
  : @fmap _ _ Reverse tt tt (a, b) ≈S @fmap _ _ Reverse tt tt (c, d).
Proof.
  assert (K : @HomEq B(P) tt tt (a, b) (c, d)) by (split; assumption).
  setoid_rewrite K. reflexivity.
Qed.

Context (M : Monoid@{e h l})
  `{HM : !IsCommMagma M}.

Definition weak_forward_without_group
  := CommMonoidShearF M.

Context (K : Group@{e h l})
  `{HK : !IsCommMagma K}.

Definition reverse_sizes
  := CommGroupShearInvF K.

Definition reverse_sizes_left
  := comm_group_shear_l K.

Definition reverse_sizes_right
  := comm_group_shear_r K.

End IndependentSizes.
