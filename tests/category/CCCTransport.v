From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.CCC.Functor
  Cat.CatCat
  Cat.CCC.Core
  Cat.Terminal
  Cat.Natural
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Equivalence.CCC.
From Cats.Set.Category Require Import
  Core
  CCC.
From Cats Require Import Data.Bool.Group.

(** Importing transport constructors must not select a concrete CCC model. *)

Fail Definition unchosen_transport_model
  : CCC
  := ltac:(typeclasses eauto).

(** The two categories retain opposite strict hom/equality size orderings,
    including in the transported choices and both bundled functors. *)

Section IndependentLevels.
Universes o h p l.
Constraint h < p.
Constraint p < l.
Context (C : CCC@{o h p l l}) (D : CCC@{o p h l l})
  (F : Fct C D) (G : Fct D C)
  (u : G ∘F F ≅N IdF) (v : F ∘F G ≅N IdF).

Definition low_eq_transport
  : CCC
  := QuasiInvCCC u v.
Definition high_eq_transport
  : CCC
  := QuasiInvCCC v u.
Definition mixed_forward_ccc_functor
  : CCCFct C low_eq_transport
  := QuasiInvCCCF (D := low_eq_transport) u v.
Definition mixed_inv_ccc_functor
  : CCCFct low_eq_transport C
  := QuasiInvCCCF (C := low_eq_transport) v u.

Example transport_keeps_target
  : CCCToCartCat low_eq_transport
    = MakeCartCat D (QuasiInv_HasTerminal u v)
        (QuasiInv_HasProduct u v)
  := eq_refl.
Example forward_keeps_functor
  : CartFctToFct (CCCFctToCartFct mixed_forward_ccc_functor) = F
  := eq_refl.
Example inv_keeps_functor
  : CartFctToFct (CCCFctToCartFct mixed_inv_ccc_functor) = G
  := eq_refl.

(** The object formula needs only the functors. Transport infers them from
    the isomorphisms and computes the same object. *)

Example transported_exponential_object (X Y : D)
  : @exp D (QuasiInv_HasProduct u v) (QuasiInv_HasExponential u v) Y X
    = QuasiInvExp F G X Y
  := eq_refl.

End IndependentLevels.

(** A single relative interface suffices on the source. Both routes to
    finite products preserve the very same terminal and product choices. *)

Section RelativeTransport.
Context {C D : Cat} (e : C ≃C D) `{HC : !HasCC C}.

Let transported := Equivalence_HasCC e.

Example transported_terminal
  : HasCC_hasTerminal transported = HasCart_hasTerminal (Equivalence_HasCart e)
  := eq_refl.

Example transported_product
  : HasCC_hasProduct transported = Equivalence_HasProduct e
  := eq_refl.

Example transported_closed
  : CCCToHasCC (EquivalenceCCC e) = transported
  := eq_refl.

Fail Definition target_default : HasCC D := ltac:(typeclasses eauto).

Context (other : HasCC C).

Example selected_exponentials
  : HasCC_hasExponential (Equivalence_HasCC e (HC := other))
    = QuasiInv_HasExponential (fst e.2.2) (snd e.2.2)
        (PC := HasCC_hasProduct other) (EC := HasCC_hasExponential other)
  := eq_refl.

Fail Check (eq_refl : Equivalence_HasCC e (HC := other) = transported).

End RelativeTransport.

(** A terminal choice can live strictly above the category laws.
    The source needs no exponential structure. *)

Section CartesianOnly.
Universes o h p l t.
Constraint l < t.
Context {C : Cat@{o h p l l}} {D : Cat}
  (F : Fct C D) (G : Fct D C)
  (u : G ∘F F ≅N IdF) (v : F ∘F G ≅N IdF)
  `{T : !HasTerminal@{o h p l t} C} `{P : !HasProduct C}.

Example transported_cartesian
  : QuasiInv_HasCart u v
    = MakeHasCart D (QuasiInv_HasTerminal u v)
        (QuasiInv_HasProduct u v)
  := eq_refl.

Example transported_cartesian_functor
  : @CartFct C D T P
  := QuasiInvCartF u v.

End CartesianOnly.

(** Transport to a different category presentation, using the existing
    double-opposite equivalence and setoid models. Operations must compute
    through the lifted evaluations and Type-valued universal witnesses. *)

Module TransportComputations.

Definition E
  : SetCat ≃C ((SetCat^op)^op)
  := iso_symm (op_involution SetCat).
Definition TransportedCCC
  := EquivalenceCCC E (HC := SetCat_HasCC).

Example transported_pair_computes
  : @pair ((SetCat^op)^op) (CartCat_hasProduct TransportedCCC)
      BoolS BoolS BoolS id_resp id_resp true = (true, true).
Proof. reflexivity. Qed.

Example transported_eval_computes
  : @Cats.Cat.Exponential.Core.eval ((SetCat^op)^op)
      (CartCat_hasProduct TransportedCCC)
        (CCC_hasExponential TransportedCCC)
      BoolS BoolS (id_resp, true) = true.
Proof. reflexivity. Qed.

Example transported_curry_computes
  : @curry ((SetCat^op)^op) (CartCat_hasProduct TransportedCCC)
      (CCC_hasExponential TransportedCCC) BoolS BoolS BoolS
      (@Cats.Cat.Product.Core.π2 ((SetCat^op)^op)
        (CartCat_hasProduct TransportedCCC) BoolS BoolS) false true
        = true.
Proof. reflexivity. Qed.

Example transported_exponential_inv_computes
  : (fct_exp (PreservesExp := CCCFct_preservesExp
      (EquivalenceCCCF (C := SetCat_CCC) E)) BoolS BoolS).1
      id_resp true = true.
Proof. reflexivity. Qed.
End TransportComputations.
