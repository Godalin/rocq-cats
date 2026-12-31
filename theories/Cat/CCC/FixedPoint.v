From Cats Require Import
  Order.Reachability.Core
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope hom_scope.

(** * Collapse of Reachability

    Apply the operator to the name of the identity. Every
    object has a point, hence every pair admits an arrow.
    This does not identify parallel arrows. *)

(** * 可达偏序的退化

    将算子作用于恒等态射的名字。每个对象都有全局元素，
    任意两对象之间就有态射。平行态射仍可互不相等。 *)

Section Reach.
Context {C : CCC} (r : ∀ A : C, Hom ((A ^ A)%ob) A).

Definition fix_point_at (A : C)
  : Hom (Term (C := C)) A
  := r A ∘ (ƛ π2).

Definition fix_reachable (X Y : C)
  : Hom X Y
  := fix_point_at Y ∘ !.

Definition fix_reach_eq (X Y : ReachPoset C)
  : X ≈S Y
  := (fix_reachable X Y, fix_reachable Y X).

End Reach.
