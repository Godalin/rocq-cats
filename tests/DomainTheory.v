From Cats.DomainTheory Require Import Sobriety FixedPoint.
From Cats.Data.Nat Require Import ScottModel.

#[local]
Open Scope order_scope.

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

End Maps.

Section LargeJoins.
Universes u e r i.
Constraint Set < u, u < e, e < r, r < i.
Context (D : DCPO@{u e r i}) `{!HasBottom D} (f : ScottMap D D).

Example countable_iteration
  : f (kleene f) ≈S kleene f
  := kleene_fixed f.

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
