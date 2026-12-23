From Cats.Set.Simplicial Require Import Filling.
From Cats.Set.Category Require Import Product.
From Cats Require Import Cat.Functor.FiniteProducts.

(** * Native Matching and Independent Witness Sizes *)

Section MembershipAboveEquality.
Universes o h e l u p m.
Constraint h < e, e < p, p < m, m < u, u < o, o < l.
Context {C : Cat@{o h e l l}} {A : C}
    (S : Sieve@{m _ _ _ o h e l} C A)
    {P Q : Fct (C^op) SetCat@{u p _ _}}
    (r : P ⇒ Q) (s : Q ⇒ P) (R : (r ∘Nv s) ≈N IdN)
    (hQ : SievePsh S ⇒ Q)
    (F : ∃ x : P A, is_sieve_filler S (s ∘Nv hQ) x).

Definition high_membership_retraction
  : ∃ y : Q A, is_sieve_filler S hQ y
  := sieve_filler_retract S r s R hQ F.

Example high_membership_value
  : high_membership_retraction.1 = r A F.1
  := eq_refl.

End MembershipAboveEquality.

Section EqualityAboveValues.
Universes o h e l u p m.
Constraint h < e, e < m, m < u, u < p, p < o, o < l.
Context {C : Cat@{o h e l l}} {A : C}
    (S : Sieve@{m _ _ _ o h e l} C A)
    {P Q : Fct (C^op) SetCat@{u p _ _}}
    (r : P ⇒ Q) (s : Q ⇒ P) (R : (r ∘Nv s) ≈N IdN)
    (hQ : SievePsh S ⇒ Q)
    (U : ∀ hP : SievePsh S ⇒ P, ∃ x : P A,
      is_unique (R := carrier_equiv (P A)) (is_sieve_filler S hP) x).

Definition high_equality_unique_retraction
  : ∃ y : Q A,
      is_unique (R := carrier_equiv (Q A)) (is_sieve_filler S hQ) y
  := sieve_unique_filler_retract S r s R U hQ.

Example high_equality_value
  : high_equality_unique_retraction.1 = r A (U (s ∘Nv hQ)).1
  := eq_refl.

End EqualityAboveValues.

(** ** Simplicial Choices at Both Strict Value Orders *)

Section LowerValueEquality.
Universes u p.
Constraint p < u.
Context {X Y : Fct (Δ^op) SetCat@{u p _ _}}
    (r : X ⇒ Y) (s : Y ⇒ X) (R : (r ∘Nv s) ≈N IdN)
    (HX : HasKanFillers X) (HY : HasKanFillers Y)
    (CX : IsCoskeletal X 2) (CY : IsCoskeletal Y 2).

Definition low_equality_retract_kan : HasKanFillers Y
  := retract_HasKanFillers r s R HX.

Definition low_equality_product_kan
  : HasKanFillers (@PointwiseProductF _ _ SetCat_HasProduct X Y)
  := product_HasKanFillers HX HY.

Definition low_equality_product_cosk
  : IsCoskeletal (@PointwiseProductF _ _ SetCat_HasProduct X Y) 2
  := product_IsCoskeletal CX CY.

Definition low_equality_iso_kan (e : X ≅N Y) : HasKanFillers Y
  := nat_iso_HasKanFillers e HX.

End LowerValueEquality.

Section HigherValueEquality.
Universes u p.
Constraint u < p.
Context {X Y : Fct (Δ^op) SetCat@{u p _ _}}
    (r : X ⇒ Y) (s : Y ⇒ X) (R : (r ∘Nv s) ≈N IdN)
    (HX : HasKanFillers X) (HY : HasKanFillers Y)
    (CX : IsCoskeletal X 2) (CY : IsCoskeletal Y 2).

Definition high_equality_retract_cosk : IsCoskeletal Y 2
  := retract_IsCoskeletal r s R CX.

Definition high_equality_product_kan
  : HasKanFillers (@PointwiseProductF _ _ SetCat_HasProduct X Y)
  := product_HasKanFillers HX HY.

Definition high_equality_product_cosk
  : IsCoskeletal (@PointwiseProductF _ _ SetCat_HasProduct X Y) 2
  := product_IsCoskeletal CX CY.

Definition high_equality_iso_cosk (e : X ≅N Y) : IsCoskeletal Y 2
  := nat_iso_IsCoskeletal e CX.

End HigherValueEquality.

(** Derived unique filling supports actual boundary rewriting. *)

Section BoundaryRewriting.
Context {X : Fct (Δ^op) SetCat} {k : nat} (H K : IsCoskeletal X k)
    (n : nat) (b c : BoundaryS X (S (k + n))) (E : b ≈S c).

Example unique_fill_rewriting
  : @coskeletal_fill_resp X k H n b ≈S @coskeletal_fill_resp X k H n c.
Proof. rewrite E. reflexivity. Qed.

Example independent_choices_agree
  : @coskeletal_fill_resp X k H n b ≈S @coskeletal_fill_resp X k K n b.
Proof. apply coskeletal_fill_choices. Qed.

End BoundaryRewriting.
