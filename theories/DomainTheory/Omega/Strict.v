From Cats.DomainTheory.Omega Require Export
  FixedPoint.
From Cats.Set.Category Require Import
  Core.

#[local]
Open Scope order_scope.

(** * Strict Continuous Maps

    A strict map preserves the chosen bottom. Keep this law
    separate from continuity so a recursive endomap can still
    send bottom to a defined value. *)

(** * 严格连续映射

    严格映射保持选定的底元素。将这条定律与连续性分开，
    使递归自映射仍能将底元素送到有定义的值。 *)

Minks.Mixin IsStrict (D E : OmegaCPPO) (f : D → E)
  :=
  { map_bottom : f ⊥ ≈S ⊥ }.

Arguments map_bottom {_ _ _ _}.

Minks.Struct StrictOmegaMap (D E : OmegaCPPO)
  extends OmegaMap D E
  with  isStrict : IsStrict [D, E, omegaFunction].

Definition StrictOmegaId (D : OmegaCPPO)
  : StrictOmegaMap D D.
Proof.
  refine (StrictOmegaMapOfOmegaMap D D (OmegaId D) _).
  constructor. reflexivity.
Defined.

Definition StrictOmegaComp {D E F : OmegaCPPO}
    (g : StrictOmegaMap E F) (f : StrictOmegaMap D E)
  : StrictOmegaMap D F.
Proof.
  refine (StrictOmegaMapOfOmegaMap D F (OmegaComp g f) _).
  constructor. transitivity (g ⊥).
  - exact (omega_proper g _ _ (map_bottom (f := f))).
  - exact (map_bottom (f := g)).
Defined.

(** Forgetting strictness leaves the underlying map unchanged.
    In particular, arrow equality is still pointwise. *)

(** 遗忘严格性不改变底层映射，态射相等仍为逐点相等。 *)

#[program]
Definition OmegaCPPORestriction
  : HomRestriction OmegaCPOCat OmegaCPPO OmegaCPPOToOmegaCPO
  :=
  {|arrow := StrictOmegaMap
  ; underlying := StrictOmegaMapToOmegaMap
  ; lift_id := StrictOmegaId
  ; lift_comp _ _ _ := StrictOmegaComp
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition StrictOmegaCPPOCat
  : Cat
  := RestrictedCat OmegaCPPORestriction.

Definition StrictOmegaForgetF
  : Fct StrictOmegaCPPOCat OmegaCPOCat
  := RestrictedInclusionF OmegaCPPORestriction.

Definition StrictOmegaSetF
  : Fct StrictOmegaCPPOCat SetCat
  := OmegaCPOSetF ∘F StrictOmegaForgetF.

(** A strict endomap already fixes bottom. *)

(** 严格自映射已经固定了底元素。 *)

Lemma strict_kleene_bottom {D : OmegaCPPO} (f : StrictOmegaMap D D)
  : omega_kleene f ≈S ⊥.
Proof.
  apply leq_antisym; [|apply bottom_leq].
  apply omega_kleene_leq. apply leq_of_equiv.
  exact (map_bottom (f := f)).
Qed.

(** ** Fixed Point Fusion

    Strictness aligns the initial stages, commutation aligns
    the successors, and continuity transports the limit. *)

(** ** 不动点融合

    严格性使初始项对应，交换条件使后继项对应，
    连续性将这种对应传到极限。 *)

Section Fusion.
Context {D E : OmegaCPPO} (h : StrictOmegaMap D E)
  (f : OmegaMap D D) (g : OmegaMap E E)
  (commutes : ∀ x, h (f x) ≈S g (h x)).

Lemma omega_approx_fusion (n : nat)
  : h (omega_approx f n) ≈S omega_approx g n.
Proof.
  induction n.
  - exact (map_bottom (f := h)).
  - transitivity (g (h (omega_approx f n))).
    + apply commutes.
    + exact (omega_proper g _ _ IHn).
Qed.

Lemma omega_kleene_fusion
  : h (omega_kleene f) ≈S omega_kleene g.
Proof.
  pose proof (omega_continuous (f := h) _ (omega_approx_step f))
    as H.
  apply leq_antisym.
  - apply (snd H). intro n.
    change (h (omega_approx f n) ≤ omega_kleene g).
    rewrite omega_approx_fusion. apply leq_omega_join.
  - apply omega_join_leq. intro n.
    rewrite <- omega_approx_fusion. exact (fst H n).
Qed.

End Fusion.
