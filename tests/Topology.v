From Cats.Topology Require Import
  Adjunction Basis Limit Point Localization.
From Cats.Cat Require Import Product.Core Coproduct.Core.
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

(** Inverse image is contravariant on frames. Membership in
    a pulled-back union retains the index and the witness. *)

Section Opens.
Universes u e m o.
Constraint Set < m, m < o, o < u, u < e.
Context {X Y Z : TopSpace@{u e m o}}
  (f : Hom[TopCat] X Y) (g : Hom[TopCat] Y Z) (x : X).

Example inverse_image_comp (W : OpenSet Z)
  : fmap OpenF (g ∘ f) W x = W (g (f x))
  := eq_refl.

Example preimage_union {I : Type@{m}} (F : I → OpenSet Y)
    (i : I) (h : F i (f x))
  : fmap OpenF f (ajoin (S := OpenFrame Y) F) x
  := (i; h).

Example preimage_rewrite (U : OpenSet Y) (y : X) (E : x ≈S y)
  : OpenPreimage f U x → OpenPreimage f U y.
Proof. rewrite E. exact (λ h, h). Qed.

End Opens.

(** The comparison holds even if principal upper sets would
    have membership witnesses too large for this topology. *)

Section LargeComparisons.
Universes m u e r o.
Constraint Set < m, m < u, u < e, e < r, r < o.
Context (P : Preorder@{u e r}).
Let X := AlexSpace@{u e r m o} P.

Example alex_frames
  : OpenFrame X ≅[FrameCat] UpperSetFrame P
  := alex_open_iso P.

Example alex_membership (U : OpenSet X) (x : P)
  : (alex_frames.1 U) x = U x
  := eq_refl.

End LargeComparisons.

Section SpaceConstructions.
#[local]
Existing Instance TopCat_HasProduct.
#[local]
Existing Instance TopCat_HasCoproduct.
Context (X Y Z : TopSpace)
  (f : Hom[TopCat] Z X) (g : Hom[TopCat] Z Y).

Example product_points (z : Z)
  : ⟨f, g⟩ z = (f z, g z)
  := eq_refl.

Example coproduct_points (z : Z)
  : ⦗f, f⦘ (inl z) = f z
  := eq_refl.

Example subspace_points (U : X → Type) (h : ∀ z, U (f z)) (z : Z)
  : subspace_inclusion U (subspace_lift U f h z) = f z
  := eq_refl.

Example quotient_points (R : Z → Z → Type)
    (h : ∀ x y, R x y → f x ≈S f y) (z : Z)
  : quotient_desc R f h (quotient_proj R z) = f z
  := eq_refl.

End SpaceConstructions.

Section Classification.
Universes u e m o.
Constraint Set < u, u < e, e < m, m < o.
Context (X : TopSpace@{u e m o}) (U : OpenSet X) (x : X).

Example classifying_inverse_image
  : OpenPreimage (classify_open U) generic_open x = U x
  := eq_refl.

Example classify_evaluation
  : (Sierpinski_sober (evaluation Sierpinski
      (classify_open U x))).1 = U x
  := eq_refl.

Context `{!HasBasis X}.

Example interior_at_point
  : interior (X := X) U x ↔ is_neighborhood x U
  := interior_neighborhood U x.

Example implication_open (V : OpenSet X)
  : OpenSet X
  := imply (S := OpenHeyting (X := X)) U V.

End Classification.

(** Contraction computes on membership witnesses. Ring maps
    act contravariantly even with distinct equality and law
    universes. *)

Section PrimeSpectrum.
Universes u e l.
Constraint Set < u, u < e, e < l.
Context {R S : CommRing@{u e l}} (f : RingMap R S)
    (P : Spectrum S) (a : R).

Example contraction_value
  : fmap SpectrumF f P a = P (f a)
  := eq_refl.

Example distinguished_value
  : DistinguishedMap R a (fmap SpectrumF f P) = (¬ P (f a))
  := eq_refl.

Example pull_distinguished
  : Distinguished R a (fmap SpectrumF f P)
    = Distinguished S (f a) P
  := eq_refl.

Example rewrite_basic (b : R) (h : a ≈S b)
  : Distinguished R a ≈S Distinguished R b.
Proof. rewrite h. reflexivity. Qed.

End PrimeSpectrum.

(** Both directions preserve the actual membership predicate
    at distinct ring universes. *)

Section QuotientSpectrum.
Universes u e l.
Constraint Set < u, u < e, e < l.
Context {R : CommRing@{u e l}} (I : Ideal R).
Let Q := QuotientCommRing I.

Example quotient_point (P : Spectrum Q) (x : R)
  : ((QuotientCommRing_spectrum_iso I).1 P).1 x = P x
  := eq_refl.

Example quotient_descent (P : VanishingSpace I) (x : R)
  : (QuotientCommRing_spectrum_iso I).2.1 P x = P.1 x
  := eq_refl.

Example quotient_order (P : PrimePoset Q) (x : R)
  : ((QuotientCommRing_prime_iso I).1.1 P).1 x = P x
  := eq_refl.

Example closed_ideal_locus
    (J : ClosedPoset (P := RingIdealPoset R) (PrimeClos R))
    (P : PrimePoset R)
  : ((vanishing_fixed_iso R).1.1 J).1 P
    = vanishing (R := R) J.1 P
  := eq_refl.

End QuotientSpectrum.

(** Check both maps on a nontrivial mix of universes. Extension
    uses only the numerator. Contraction inserts denominator one. *)

Section LocalizedSpectrum.
Universes u e l.
Constraint Set < u, u < e, e < l.
Context {R : CommRing@{u e l}} (a : R).
Let L := LocalizeAt a.

Example extend_value
    (P : Subspace (X := Spectrum R) (Distinguished R a))
    (x : R) (n : nat)
  : (LocalizeAt_spectrum_iso a).2.1 P (x,n) = P.1 x
  := eq_refl.

Example restrict_value (P : Spectrum L) (x : R)
  : ((LocalizeAt_spectrum_iso a).1 P).1 x = P (x,0%nat)
  := eq_refl.

Example localized_quotient_value (I : Ideal R)
    (P : VanishingOpen I a) (x : R) (n : nat)
  : (LocalizedQuotient_spectrum_iso I a).2.1 P (x,n) = P.1 x
  := eq_refl.

End LocalizedSpectrum.
