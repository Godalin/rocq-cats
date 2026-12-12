From Cats Require Import
  Cat.Comonad.Kleisli
  Cat.Comonad.Store
  Instance.Bool.Group
  Instance.Set.Core
  Instance.Set.Product
  Instance.Set.Exponential.

Local Open Scope comonad_scope.

(** A store keeps the position and exposes every possible refocusing. *)
Section StoreComputation.
Let Q := @StoreComonad SetCat SetCat_HasProduct SetCat_HasExponential BoolS.

Example store_extract (f : BoolS →r BoolS) (x : bool)
  : ε[Q] BoolS (f,x) = f x
  := eq_refl.

Example store_refocus (f : BoolS →r BoolS) (x y : bool)
  : fst (δ[Q] BoolS (f,x)) y = (f,y)
  := eq_refl.

Example store_position (f : BoolS →r BoolS) (x : bool)
  : snd (δ[Q] BoolS (f,x)) = x
  := eq_refl.

End StoreComputation.

(** The generic constructions reduce to the selected maps. *)
Section CoKleisli.
Context {C : Cat} (Q : Comonad C) {X Y Z : C}
  (f g : Hom (W[Q] X) Y) (h : Hom (W[Q] Y) Z).

Example compose_reduces
  : @comp (CokleisliCat Q) X Y Z h f = h ∘ cokleisli_extend Q f
  := eq_refl.

Example extend_reduces
  : fmap (CokleisliExtendF Q) (X := X) (Y := Y) f = cokleisli_extend Q f
  := eq_refl.

Example rewrite_input (e : f ≈ g)
  : h ∘CoK[Q] f ≈ h ∘CoK[Q] g.
Proof. rewrite e. reflexivity. Qed.

End CoKleisli.
