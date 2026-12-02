From Cats Require Import
  Cat.Core
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Comparison
  Cat.Functor.ExponentialPreservation.

(** * Selected Exponential Comparison Data

    Primitive projection must retain abstract selected transposes even
    when their Type-valued universal-property laws cannot reduce. These
    checks require no equality between functions or law witnesses. *)

Section SelectedCandidates.
Universes o h e l.
Constraint h < e, e < o, o < l.
Context {C : Cat@{o h e l l}} {HP : HasProduct C}.
Context {X Y E E' : C} {ev : Hom (E × X) Y} {ev' : Hom (E' × X) Y}.
Context (HE : is_exp X Y E ev) (HE' : is_exp X Y E' ev').

(** The forward map does not inspect the target's laws. *)

Example candidate_selected_forward
  : (exp_unique HE HE').1 = (HE' E ev).1
  := eq_refl.

(** The inverse likewise does not inspect the source's laws. *)

Example candidate_selected_inverse
  : (exp_unique HE HE').2.1 = (HE E' ev').1
  := eq_refl.

End SelectedCandidates.

(** ** Inverse of the Canonical Functor Comparison

    The image universal property chooses the inverse by transposing the
    selected target evaluation. Keep this primitive computation abstract. *)

Section SelectedComparisonInverse.
Context {C D : Cat} (F : Fct C D).
Context {PC : HasProduct C} {EC : HasExponential PC}
    {PD : HasProduct D} {ED : HasExponential PD}.
Context (products : ∀ X Y : C,
    is_product (F X) (F Y) (F ((X × Y)%ob)) (fmap F π1) (fmap F π2)).
Context (X Y : C).
Context (image : @is_exp D PD (F X) (F Y) (F ((Y ^ X)%ob))
    (fmap F eval ∘ preserved_product_inv F products ((Y ^ X)%ob) X)).

Example comparison_selected_inverse
  : (exp_cmp_is_iso F products X Y image).1 =
      (image ((F Y ^ F X)%ob) eval).1
  := eq_refl.

End SelectedComparisonInverse.
