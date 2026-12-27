From Cats.Topology Require Import Adjunction Neighborhood.
From Cats Require Import Data.Bool.Order.

#[local]
Open Scope order_scope.

Example forget_faithful
  : is_faithful TopForgetF
  := restricted_inclusion_faithful TopRestriction.

(** Maps ignore continuity witnesses. Rewriting must reach
    the generated projection in an application. *)

Section Maps.
Context {X Y : TopSpace} (f g : ContMap X Y)
  (E : @HomEq TopCat X Y f g).

Example rewrite_value (x : X)
  : f x ≈S g x.
Proof. rewrite E. reflexivity. Qed.

Example equal_presentations (U V : X → Type)
    (H : pointwise_relation X iffT U V) (h : is_open X U)
  : is_open X V.
Proof. rewrite <- H. exact h. Qed.

End Maps.

(** Small opens on large setoids do not require resizing. *)

Section SmallOpens.
Universes m o u e.
Constraint Set < m, m < o, o < u, u < e.
Context (X : TopSpace@{u e m o}) (f : ContMap X X).

Example composite
  : ContMap X X
  := f ∘r f.

Example pull_open (U : X → Type@{m}) (h : is_open X U)
  : is_open X (λ x, U (f x))
  := open_preimage (f := f) h.

Example neighborhood_at_point (x : X) (U : X → Type@{m})
    (h : is_open X U) (v : U x)
  : neighborhood_contains x (open_neighborhood x h v) = v
  := eq_refl.

End SmallOpens.

(** The universal arrows and transposes compute on points. *)

Section Adjoints.
Universes e u m o.
Constraint Set < e, e < u, u < m, m < o.
Context (X : SetC@{u e}) (Y : TopSpace@{u e m o}).

Example discrete_lift (f : X →r Y) (x : X)
  : (unadjunct DiscreteAdj (X := X) (Y := Y) f) x = f x
  := eq_refl.

Example indiscrete_lift (f : Y →r X) (y : Y)
  : (adjunct IndiscreteAdj (X := Y) (Y := X) f) y = f y
  := eq_refl.

Context (P : Preorder@{u e o}).

Example alex_lift (f : MonotoneMapS P (SpecF Y)) (x : P)
  : (unadjunct AlexAdj (X := P) (Y := Y) f) x = f.1 x
  := eq_refl.

End Adjoints.

(** Principal opens may live above the comparison witnesses. *)

Section PrincipalOpens.
Universes e u r m o.
Constraint Set < e, e < u, u < r, r < m, m < o.
Context (P : Poset@{u e r}).

Example separated
  : is_t0 (AlexSpace@{u e r m o} P)
  := alex_t0@{r m _ _ _} P.

Example smallest_neighborhood (x : P) (U : P → Type@{m})
  : is_neighborhood (X := AlexSpace@{u e r m o} P) x U
    ↔ entails P (PrincipalUpper x) U
  := alex_neighborhood (P := P) x U.

End PrincipalOpens.

(** The two-point chain has one nontrivial specialization.
    Reversing the convention would swap these tests. *)

Definition TwoPoints
  : TopSpace
  := AlexSpace BoolPoset.

Example specializes_up
  : specializes (X := TwoPoints) false true.
Proof. intros U h. exact (h false true tt). Qed.

Example no_specialization_down
  : ¬ specializes (X := TwoPoints) true false.
Proof.
  intro h. exact (fst (alex_specialization (P := BoolPoset)
    true false) h).
Qed.
