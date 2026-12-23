From Cats Require Import
  Cat.Profunctor.StrongCoherence
  Cat.Monoidal.Bifct
  Cat.Diagram.Core
  Cat.Preorder.
From Cats.Set.Category Require Import
  Core
  Coend.
From Cats Require Import Data.Bool.Group.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** A genuinely small indexing category admits generated coends for every
    pair of strong profunctors at the stated common value bounds. This
    model does not assert self-indexed coends for a full SetCat. *)

Module SmallModel.
Definition C := CodiscreteCat@{Set Set Set Set} unit.
Definition T : Fct (C ×C C) C := ConstF (C ×C C) (C := C) tt.

Program Definition assocN : Tensor3LF T ⇒ Tensor3RF T := MakeNat
  {|nt _ := tt|}
  {|nat_naturality := _|}.
Next Obligation. exact tt. Qed.
Definition assocI : Tensor3LF T ≅N Tensor3RF T
  := (assocN; λ _, (tt; (tt,tt))).
Program Definition leftN : AtLF T tt ⇒ IdF := MakeNat
  {|nt _ := tt|}
  {|nat_naturality := _|}.
Next Obligation. exact tt. Qed.
Definition leftI : AtLF T tt ≅N IdF := (leftN; λ _, (tt; (tt,tt))).
Program Definition rightN : AtRF T tt ⇒ IdF := MakeNat
  {|nt _ := tt|}
  {|nat_naturality := _|}.
Next Obligation. exact tt. Qed.
Definition rightI : AtRF T tt ≅N IdF := (rightN; λ _, (tt; (tt,tt))).
Definition MC : HasMonoidal C
  := Bifct_HasMonoidal T tt assocI leftI rightI
      (λ _ _ _ _, tt) (λ _ _, tt).

Program Definition HC
    (Q P : @StrongProf@{Set Set _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC)
  : HasProfComp C C C Q P
  := {|hasProfCompCoend X Y := SetCat_Coend C (ProfCompKernel Q P X Y)|}.
#[local] Existing Instance HC.

Definition P : Fct ((C^op) ×C C) (SetCat@{Set Set _ _})
  := ConstF ((C^op) ×C C) (C := SetCat) BoolS.
Program Definition contextN (K : C) : P ⇒ ProfContext (MC := MC) P K
  := MakeNat {|nt _ := id_resp|} {|nat_naturality := _|}.
Next Obligation. intros x. reflexivity. Qed.
Program Definition S : HasProfStrength (MC := MC) P := {|prof_strengthN := contextN|}.
Next Obligation. intros x. reflexivity. Qed.
Next Obligation. intros x. reflexivity. Qed.
Next Obligation. intros x. reflexivity. Qed.
Definition A : @StrongProf _ MC := MakeStrongProf P S.

(** These applications supply all actual generated coends, with no abstract
    existence premise. They cover both complete coherence paths. *)

Definition pentagon := strong_prof_pentagon MC A A A A.
Definition triangle := strong_prof_triangle MC A A.
Definition natural_family := StrongProfAssociatorFct MC HC.
Definition tensor := StrongProfCompF MC HC.

Example family_inverse_component
  : (natural_family.2 ((A,A),A)).1.1 =
      (@StrongProfAssociator C MC A A A
        (HC A A) (HC A A)
        (HC A (@StrongProfComp C MC A A (HC A A)))
        (HC (@StrongProfComp C MC A A (HC A A)) A)).1.1
  := eq_refl.

(** The tensor is respectful on strong maps through the actual instance. *)

Example tensor_rewrite (f g : StrongProfHomS (MC := MC) A A) (E : f ≈S g)
  : fmap tensor (X := (A,A)) (Y := (A,A)) (f,f) ≈S
      fmap tensor (X := (A,A)) (Y := (A,A)) (g,g).
Proof.
  change (@carrier_equiv
    (StrongProfHomS (MC := MC) (@StrongProfComp C MC A A (HC A A))
      (@StrongProfComp C MC A A (HC A A)))
    (@StrongProfCompMap C MC A A A A (HC A A) (HC A A) f f)
    (@StrongProfCompMap C MC A A A A (HC A A) (HC A A) g g)).
  rewrite E. reflexivity.
Qed.
End SmallModel.
