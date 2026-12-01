From Cats Require Import
  Cat.Profunctor.StrongCompose
  Cat.Profunctor.Hom
  Cat.Profunctor.LeftUnit
  Cat.Profunctor.RightUnit
  Instance.Set.Core
  Instance.Set.Monoid
  Instance.Bool.Group.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Selected components of strong profunctors

    The generated native functor view and strength projection must read
    the supplied components even when a second strength is available. *)

(** Keep this test helper transparent: [inherited_component] reduces the
    selected instance to the component of a supplied bundle. *)

Definition inherited_strength {C : Cat} {MC : HasMonoidal C}
    (P : StrongProf C (MC := MC))
  : HasProfStrength (MC := MC) P.
Proof. typeclasses eauto. Defined.

Section Choices.
Context {C : Cat} `{MC : !HasMonoidal C}.
Context (P : Fct ((C^op) ×C C) SetCat)
  (first second : HasProfStrength P).

Example inferred_context (Z : C)
  : ProfContext P Z = ProfContext (MC := MC) P Z
  := eq_refl.

Definition first_prof
  : StrongProf C
  := MakeStrongProf P first.
Definition second_prof
  : StrongProf C
  := MakeStrongProf P second.

Check (fun (other : HasMonoidal C) (S : HasProfStrength (MC := other) P) =>
  MakeStrongProf P S : StrongProf C (MC := other)).

Example selected_category_objects (other : HasMonoidal C)
  : Ob (StrongProfCat C (MC := other)) = StrongProf C (MC := other)
  := eq_refl.

Example first_functor
  : StrongProfToFct first_prof = P
  := eq_refl.
Example first_strength
  : hasProfStrength first_prof = first
  := eq_refl.
Example second_strength
  : hasProfStrength second_prof = second
  := eq_refl.
Fail Check (eq_refl : hasProfStrength first_prof = second).

Example inherited_component
  : inherited_strength first_prof = first
  := eq_refl.

Example inverse_with_two_strengths (η : P ⇒ P)
    (Hη : is_prof_strength_hom (SP := first) (SQ := second) η)
    (I : η ⦂ P ≅N P)
  : is_prof_strength_hom (SP := second) (SQ := first) (η ^-1N I).
Proof. exact (prof_strength_hom_inverse (SP := first) (SQ := second) η Hη I). Qed.

Fail Definition unchosen_bundle
  : StrongProf C
  := ltac:(typeclasses eauto).
End Choices.

(** * Rewriting through the lifted composition operation

    This checks the registered Proper instance by an actual rewrite on
    subset morphisms, without comparing their preservation witnesses. *)

Section Rewriting.
Context {C : Cat} `(MC : !HasMonoidal C)
  (Q Q' P P' : StrongProf C)
  `{HC : !HasProfComp C C C Q P}
  `{HC' : !HasProfComp C C C Q' P'}.
Context (β β' : StrongProfHomS Q Q')
  (α α' : StrongProfHomS P P')
  (Eβ : β ≈S β') (Eα : α ≈S α').

Example rewrite_strength_preservation
    (η θ : P ⇒ P') (E : η ≈N θ)
    (H : is_prof_strength_hom η)
  : is_prof_strength_hom θ.
Proof. rewrite <- E. exact H. Qed.

Example rewrite_composite
  : @carrier_equiv
      (StrongProfHomS
        (@StrongProfComp C MC Q P HC) (@StrongProfComp C MC Q' P' HC'))
      (@StrongProfCompMap C MC Q Q' P P' HC HC' β α)
      (@StrongProfCompMap C MC Q Q' P P' HC HC' β' α').
Proof. rewrite Eβ, Eα. reflexivity. Qed.
End Rewriting.

(** * Actual special coends and transparent strength

    Hom-after-Hom uses the existing special co-Yoneda choice, not a
    generated full-SetCat self-indexed coend. *)

Module HomModel.
Definition C
  := SetCat@{Set Set _ _ _ _ _}.
Definition MC
  : HasMonoidal C
  := SetCartMonoidal.
Definition H
  : Fct ((C^op) ×C C) (SetCat@{Set Set _ _ _ _ _})
  := HomProf C.
Definition S
  : HasProfStrength (MC := MC) H
  := HomProfStrength MC.
Definition A
  : StrongProf C (MC := MC)
  := MakeStrongProf H S.
Definition HC
  : HasProfComp C C C H H
  := ltac:(typeclasses eauto).

Example hom_hom_prefers_left : HC = ProfLeftUnitComp H := eq_refl.

Section UnitChoices.
Context (P : Fct ((C^op) ×C C) (SetCat@{Set Set _ _ _ _ _})).

Example inferred_left_unit
  : (ltac:(typeclasses eauto) : HasProfComp C C C H P) = ProfLeftUnitComp P
  := eq_refl.
Example inferred_right_unit
  : (ltac:(typeclasses eauto) : HasProfComp C C C P H) = ProfRightUnitComp P
  := eq_refl.

Context `{chosen : !HasProfComp C C C H H}.
Example local_unit_choice
  : (ltac:(typeclasses eauto) : HasProfComp C C C H H) = chosen
  := eq_refl.
End UnitChoices.

Definition CP
  := @StrongProfComp C MC A A HC.
Definition a
  := strong_prof_id A.
Definition mapped
  := @StrongProfCompMap C MC A A A A HC HC a a.
Definition input
  : CP (BoolS,BoolS)
  := Lift (id_resp (X := BoolS)).

Example composite_identity_computes (b : bool)
  : lower (mapped.1 (BoolS,BoolS) input) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Example context_computes (z b : bool)
  : lower (pstrength[CP; BoolS] input) (z,b) = (z,b).
Proof. destruct z,b; vm_compute; reflexivity. Qed.

Example full_coend_inverse
  : (@prof_left_unit_in C C H BoolS BoolS
        (@hasProfCompCoend C C C H H HC BoolS BoolS) ∘r
      @prof_left_unit_out C C H BoolS BoolS
        (@hasProfCompCoend C C C H H HC BoolS BoolS)) ≈f id_resp.
Proof. apply prof_left_unit_in_out. Qed.
End HomModel.
