From Cats Require Import
  Cat.Core
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Product.

(** * Two Independent Candidate Choices, without Global Exponentials *)

Section Candidates.
Universes o h e l.
Constraint o < e, e < h, h < l.
Context {C : Cat@{o h e l l}} {HP : HasProduct C}.
Context {A U V E F Z : Ob C}.
Context {evU : Hom (E × A) U} {evV : Hom (F × A) V}.
Context (HU : is_exp A U E evU) (HV : is_exp A V F evV).

Example selected_transposes (f : Hom (Z × A) (U × V))
  : (product_exp HU HV Z f).1 =
      ⟨(HU Z (π1 ∘ f)).1, (HV Z (π2 ∘ f)).1⟩ := eq_refl.

Example actual_transpose_rewrite (f g : Hom (Z × A) (U × V)) (H : f ≈ g)
  : product_exp_curry HU HV f ≈ product_exp_curry HU HV g.
Proof. rewrite H. reflexivity. Qed.

Fail Definition automatic_exponentials : HasExponential HP := ltac:(typeclasses eauto).
End Candidates.
