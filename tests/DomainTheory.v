From Cats.DomainTheory Require Import
  Sobriety
  FixedPoint.
From Cats.DomainTheory.Omega Require Import
  CCC
  Strict.
From Cats.Data.Nat Require Import ScottModel.

#[local]
Open Scope order_scope.

#[local]
Open Scope order_scope.

(** Chain completeness does not quantify over index types.
    Even the function space can live entirely in Set. *)

Section SmallChains.
Context (D : OmegaCPPO@{Set Set Set}).

Example small_endomaps
  : OmegaCPO@{Set Set Set}
  := OmegaExp D D.

Example small_fix
  : OmegaMap small_endomaps D
  := OmegaFix D.

Example small_unfold (f : small_endomaps)
  : f (small_fix f) ≈S small_fix f
  := omega_kleene_fixed f.

End SmallChains.

Section OmegaLevels.
Universes u e r.
Constraint Set < u, u < e, e < r.
Context (D : OmegaCPPO@{u e r}) (f : OmegaMap D D).

Example separated_fix
  : f (OmegaFix D f) ≈S OmegaFix D f
  := omega_kleene_fixed f.

Example strict_action (g : StrictOmegaMap D D) (x : D)
  : fmap StrictOmegaSetF g x = g x
  := eq_refl.

Example chain_rewrite (x y : D) (p : x ≈S y)
  : f x ≈S f y.
Proof. rewrite p. reflexivity. Qed.

End OmegaLevels.

Section OmegaClosed.
Context (D : OmegaCPOCCC) `{!HasBottom D}.

Example categorical_fix
  : Hom[OmegaCPOCCC] (D ^ D)%ob D
  := OmegaFix D.

Example categorical_unfold (f : Hom[OmegaCPOCCC] D D)
  : f (categorical_fix f) ≈S categorical_fix f
  := omega_kleene_fixed f.

End OmegaClosed.

(** The equality universe of the original preorder is larger
    than the index universe. No equality of ideals or of their
    witnesses is needed for reconstruction. *)

Section Completion.
Universes u e r m.
Constraint Set < u, u < r, r < m, m < e.
Context (P : Preorder@{u e r}).
Let D : DCPO@{_ _ _ m} := IdealCompletion P.
Let X : TopSpace@{_ _ m _} := ScottSpace D.

Example algebraic : IsAlgebraic D
  := IdealCompletion_IsAlgebraic (P := P).

Example compact_principal (x : P)
  : is_compact (D := D) (PrincipalIdeal x)
  := principal_compact x.

Example opens : OpenFrame X ≅[FrameCat] UpperSetFrame P
  := ideal_open_iso P.

Example sober : is_sober X := IdealCompletion_sober P.

Example recover_member (A : D) (x : P)
  : point_ideal P (evaluation X A) x = A x
  := eq_refl.

Example directed_union {I : Type@{m}} (a : I → D)
    (h : is_directed a) (x : P)
  : djoin a h x = (∃ j, a j x)
  := eq_refl.

End Completion.

(** Both directions of continuity are usable on the completed
    chain. The underlying functions reduce on representatives. *)

Section Maps.
Context (f : ScottMap NatDomain NatDomain).

Example scott_map_value (n : nat)
  : fmap ScottF f (finite_stage n) = f (finite_stage n)
  := eq_refl.

Example recover_scott (g : ContMap (ScottSpace NatDomain)
    (ScottSpace NatDomain))
  : IsScott NatDomain NatDomain g
  := continuous_scott g.

Example scott_rewrite (x y : NatDomain) (h : x ≈S y)
  : f x ≈S f y.
Proof. rewrite h. reflexivity. Qed.

Example rewrite_arrow (g k : Hom[DCPOCat] NatDomain NatDomain)
    (e : g ≈ k) (x : NatDomain)
  : g x ≈S k x.
Proof. rewrite e. reflexivity. Qed.

#[local]
Existing Instance NatDomain_HasBottom.

Example omega_successor
  : OmegaFix (DCPOToOmegaCPO NatDomain)
      (ScottMapToOmegaMap DomainSucc) ≈S infinity
  := DomainSucc_kleene.

End Maps.

Section LargeJoins.
Universes u e r i.
Constraint Set < u, u < e, e < r, r < i.
Context (D : DCPO@{u e r i}) `{!HasBottom D} (f : ScottMap D D).

Example countable_iteration
  : f (kleene f) ≈S kleene f
  := kleene_fixed f.

(** Restriction to countable chains keeps the chosen
    approximants and their directed join by conversion. *)

Example forget_compute (x : D)
  : fmap DCPOToOmegaCPOF f x = f x
  := eq_refl.

Example iteration_compute
  : omega_kleene (ScottMapToOmegaMap f) = kleene f
  := eq_refl.

End LargeJoins.

Example infinity_member (n : nat)
  : (leq_infinity (finite_stage n) n (nat_le_refl n)).1 = n
  := eq_refl.

(** A recursive object at strict levels, using the exponential
    selected by the packaged cartesian closed category. *)

Section RecursiveObject.
Universes u i.
Constraint Set < i, i < u.
Context (A : DCPO@{u u u i}) `{!HasBottom A}.
Let D : DCPOCCC := DInfinity A.

Example recursive_object
  : D ≅[DCPOCCC] (D ^ D)%ob
  := DInfinity_iso A.

Example coordinate_reduction (x : A)
  : ReadStage (X := DStage A) (DStep A) O
      (embed (DInfinity_seed A) x) ≈S x.
Proof. reflexivity. Qed.

End RecursiveObject.

Example identity_application (x : NatScottModel)
  : unfold_map NatScottModel_iso
      (closed_value NatScottModel_iso (lam_abs (lam_var None))) x
    ≈S x.
Proof. apply denote_abs. Qed.
