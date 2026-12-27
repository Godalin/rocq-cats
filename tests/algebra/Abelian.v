From Cats Require Import
  Algebra.Linear.Abelian
  Cat.Limit.Additive
  Cat.Limit.Core
  Cat.Colimit.Core
  Cat.RegularFactorization
  Cat.Image.

(** The packed hierarchy supplies the same choices to the
    comparison, the exact pairs and both diagram constructions. *)

Section Packed.
Context {C : AbelianCat} {X Y : C} (f : Hom X Y).

Timeout 3 Fail Definition no_global_equalizers
  : HasEqualizer C
  := _.

Timeout 3 Fail Definition no_global_coequalizers
  : HasCoequalizer C
  := _.

Example comparison
  : Coim f ≅ Im f
  := (coim_to_im f; coim_to_im_iso f).

Example left_pair
  : is_exact (kerι f) f
  := kernel_exact f.

Example right_pair
  : is_exact f (cokerπ f)
  := cokernel_exact f.

#[local]
Existing Instance Abelian_HasRegularFactorization.

Example image_universal
  : is_image f (regular_mono f)
  := regular_factor_is_image f.

Example image_object
  : RegularFactorObj f = Im f
  := eq_refl.

Context {J : Cat} `{!HasFiniteHomCover J}.

Example limits
  : HasLimitsOfShape C J
  := AdditiveFiniteLimits.

Example colimits
  : HasColimitsOfShape C J
  := AdditiveFiniteColimits.

End Packed.

#[local]
Open Scope additive_scope.

Section GroupComputations.
Universes u.
Context {A B : AbGroup@{u u u}} (f : MonoidMap A B).

Example group_projection (y : B)
  : cokerπ (C := AbGroupCat) f y = y
  := eq_refl.

Example group_comparison (x : A)
  : (coim_to_im (C := AbGroupCat) f x).1 = f x
  := eq_refl.

Example group_inverse (y : Im (C := AbGroupCat) f)
  : (coim_to_im_iso (C := AbGroupCat) f).1 y = - (y.2.1)
  := eq_refl.

End GroupComputations.

Section ModuleComputations.
Universes u e l v s t.
Constraint e < u, u < l, l < v, v < s, s < t.
Context {R : Ring@{u e l}}
  {V W : LModule@{u e l v v v s t} R} (f : LinearMap V W).

Example linear_comparison (x : V)
  : (coim_to_im (C := ModuleCat R) f x).1 = f x
  := eq_refl.

Example linear_inverse (y : Im (C := ModuleCat R) f)
  : (coim_to_im_iso (C := ModuleCat R) f).1 y = - (y.2.1)
  := eq_refl.

End ModuleComputations.
