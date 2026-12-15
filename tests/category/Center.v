From Cats Require Import
  Cat.Monoidal.Center.

(** Before any concrete models are imported, an unqualified query
    must not generate ever deeper centers. *)

Timeout 3 Check is_central.

From Cats Require Import
  Cat.Computational.Freyd
  Instance.Bool.Group
  Instance.Set.State
  Instance.Set.Terminal.
From Cats.Set Require Import
  Constant.

Local Open Scope monoidal_scope.

(** The center can enlarge the Hom carrier to hold exchange witnesses.
    Keep the original objects and the separate equality level. *)

Section Levels.
Universes p u o v.
Constraint p < u, u < o, o < v.
Context (C : Cat@{o u p u u}) `{B : !HasBinoidal C}.

Definition large_center : Cat@{o v p v v} := CenterCat C.
Definition inclusion : Fct large_center C := CenterF C.

Context `{A : !HasTensorAssoc C}.

Definition without_unit : SemigroupalCat := CenterSemigroupalCat C.

Example tensor_computes {X Y Z W : large_center}
    (f : Hom X Y) (g : Hom Z W)
  : fmap inclusion (f ⊗ g) = tensor_sequence f.1 g.1
  := eq_refl.

End Levels.

(** The exported Minks interfaces assemble over packed parents.
    The selected inverses survive restriction and projection. *)

Section Packed.
Context (P : PremonoidalCat) (S : SymPremonoidalCat).

Definition monoidal_center : HasMonoidal (CenterCat P) := _.
Definition symmetric_center : HasSymMonoidal (CenterCat S) := _.

(** The guard still admits known centers through a local alias. *)

Let D := CenterCat P.
Definition restricted_actions : HasBinoidal D := _.
Definition iterated_actions : HasBinoidal (CenterCat D) := _.

Example inverse_computes (X Y Z : CenterMonoidalCat P)
  : fmap (CenterF P) α⁻¹[X; Y; Z]
    = (tensor_assoc (C := P) X Y Z).2.1
  := eq_refl.

Example unit_computes (X : CenterMonoidalCat P)
  : fmap (CenterF P) λ⁻¹[X] = (tensor_unitor_l (C := P) X).2.1
  := eq_refl.

End Packed.

(** State updates need not commute. Restricting to central computations
    still yields the original pure swap and leaves the state intact. *)

Local Definition D := FreydPremonoidal (StateArrow BoolS).
Local Definition Z := CenterSymMonoidalCat D.

Local Definition write (b : bool) : Hom[D] UnitS UnitS
  := const[UnitS] (state_put (R := BoolS) b).

Example write_not_central (H : is_central (write true))
  : False
  := Bool.diff_true_false
       (snd (fst (H UnitS UnitS (write false)) (tt, tt) false)).

Example state_swap (x y s : bool)
  : fmap (CenterF D) (tensor_sym (C := Z) BoolS BoolS) (x, y) s
    = ((y, x), s)
  := eq_refl.
