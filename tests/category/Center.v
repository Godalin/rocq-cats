From Cats Require Import
  Cat.Monoidal.Center.

(** Before any concrete models are imported, an unqualified query
    must not generate ever deeper centers. *)

Timeout 3 Check is_central.

From Cats Require Import
  Cat.Computational.Arrow.Kleisli
  Cat.Computational.Freyd
  Data.Bool.Group.
From Cats.Set.Computational Require Import
  Reader
  State.
From Cats.Set.Category Require Import Terminal.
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

(** The lift works before any associator is available. The chosen
    inverse of a competing comparison must survive inclusion. *)

Context (D : Cat) (F : Fct D C) (H : is_central_fct F).
Let L : Fct D large_center := CenterLiftF F H.

Example lift_computes {X Y : D} (f : Hom X Y)
  : fmap inclusion (fmap L f) = fmap F f := eq_refl.

Example comparison_identity (X : D)
  : (CenterLiftIso F H).1 X = id[F X] := eq_refl.

Context (G : Fct D large_center) (i : inclusion ∘F G ≅N F)
  (Hi : ∀ X, is_central (i.1 X)).
Let j : G ≅N L := CenterLiftComparison F H G i Hi.

Example comparison_inverse (X : D)
  : fmap inclusion (j.2 X).1 = (i.2 X).1 := eq_refl.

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

Example read_not_pure
    (H : is_full (FreydCenterF (KleisliArrow (ReaderStrongM BoolS))))
  : False
  := Bool.diff_true_false (reader_center_full_eq BoolS H true false).

Section StateLevels.
Universes r e u p.
Constraint e < r, r < p, p < u.
Context {R : SetC@{r e}} (s : R) (X Y : SetC@{u p}).
Let J := FreydCenterF (StateArrow@{r e u p _ _ _ _} R).

Example state_preimage (g : Hom (J X) (J Y)) (x : X)
  : (fst (state_center_fully_faithful s) X Y g).1 x
    = fst (g.1 x s)
  := eq_refl.

End StateLevels.
