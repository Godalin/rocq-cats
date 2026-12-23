From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Pullback
  Cat.Morphism
  Topos.Sub.
From Cats.Set.Category Require Import Core.
From Cats Require Import
  Cat.Coproduct.Core
  Cat.Coequalizer
  Cat.Equalizer
  Cat.Pushout.
From Cats.Set.Category Require Import
  Limit
  Colimit
  Pushout.

From Cats.Set.Simplicial Require Import Vertex.Coskeletal.

(** Coskeletal vertex-nerve structures also require explicit enabling. *)

Section VertexCoskeletalChoice.
Context {X : SetC} {C : Cat} (T : Fct (EqGpd X) C).

Fail Definition unchosen_vertex_coskeletal
  : Nᵥ(T) ⦂ Cosk[2%nat]
  := ltac:(typeclasses eauto).
End VertexCoskeletalChoice.

(** Coproducts, equalizers, coequalizers and pushouts require explicit choices. *)

Fail Definition unchosen_set_coproducts
  : HasCoproduct SetCat
  := ltac:(typeclasses eauto).
Fail Definition unchosen_set_coequalizers
  : HasCoequalizer SetCat
  := ltac:(typeclasses eauto).
Fail Definition unchosen_set_equalizers
  : HasEqualizer SetCat
  := ltac:(typeclasses eauto).
Fail Definition unchosen_set_pushouts
  : HasPushout SetCat
  := ltac:(typeclasses eauto).

Section Pullback.
Context {C : Cat} `{HP : !HasPullback C}.
Context {X Y Z P : @Ob C} (f : Hom X Z) (g : Hom Y Z).
Context (p1 : Hom P X) (p2 : Hom P Y).

(** A pair of legs alone must not supply a mediator for a noncommuting cone. *)

Fail Definition mediator_without_commutativity : Hom P (Pb f g) :=
  @pb C HP X Y Z f g P p1 p2.

End Pullback.

Section Classifier.
Context {C : Cat} `{HT : !HasTerminal C} `{HC : !HasSubObjClassifier HT}.
Context {X Y : @Ob C} (m : X ↣ Y).

(** The selected square is not evidence that an arbitrary candidate classifies m. *)

Fail Definition arbitrary_candidate_unique (c : Hom Y Ω) : c ≈ χ m :=
  that (classifier_char_unique (m := m)) c (this (classifier_char_unique (m := m))).

End Classifier.

From Cats Require Import Cat.Monoidal.Cartesian.
From Cats.Set.Category Require Import Monoid.

(** The standard terminal object and products induce the cartesian tensor on setoids. *)

Definition inferred_set_monoidal
  : HasMonoidal SetCat
  := ltac:(typeclasses eauto).

(** The same tensor supplies the underlying binoidal actions. *)

Definition inferred_set_binoidal
  : HasBinoidal SetCat
  := ltac:(typeclasses eauto).

From Cats Require Import
  Cat.Monoidal.Premonoidal.

(** ** Independent Premonoidal Choices

    A fixed tensor may have only an associator or only unitors. Inheriting
    one package must not select the other or a complete extension. *)

Section AssociatorChoice.
Context {C : Cat} `{BC : !HasBinoidal C} `{AC : !@HasTensorAssoc C BC}.

Fail Definition unchosen_unitors
  : @HasTensorUnitors C BC
  := ltac:(typeclasses eauto).

End AssociatorChoice.

(** Unit choices alone likewise select no associator. *)

Section UnitorChoice.
Context {C : Cat} `{BC : !HasBinoidal C} `{UC : !@HasTensorUnitors C BC}.

Fail Definition unchosen_associator
  : @HasTensorAssoc C BC
  := ltac:(typeclasses eauto).

End UnitorChoice.

From Cats Require Import
  Cat.Monoidal.Constant.

(** Bundling the underlying functor must not register a chosen lax structure
    for the concrete model. Clients choose identity or constant explicitly. *)

Fail Definition unchosen_set_lax_monoidal
  : LaxMonoidalFct SetCat SetCat
  := ltac:(typeclasses eauto).

(** Adding invertible comparisons must not choose a monoidal functor. *)

Fail Definition unchosen_set_monoidal_fct
  : MonoidalFct SetCat SetCat
  := ltac:(typeclasses eauto).

From Cats Require Import
  Cat.Applicative.Core.

(** Importing the theory must not select an Applicative on the model. *)

Fail Definition unchosen_set_applicative
  : Applicative SetCat
  := ltac:(typeclasses eauto).

From Cats Require Import Cat.Functor.Core.
From Cats.Set.Fam Require Import
  Core
  Fixed
  Cat.
From Cats Require Import Cat.Presheaf.Sieve.Matching.

(** Canonical projections infer the specified set equality from the carrier
    types, without an explicit set annotation or comparison of law fields. *)

Definition inferred_family_map_equality {X : SetC} {A B : FamS X}
    (f g : A →Fam B)
  : Type
  := f ≈S g.

Definition inferred_matching_equality {C : Cat} {A : @Ob C}
    {I : Type} {D : I → @Ob C} (g : ∀ i, Hom (D i) A)
    (P : Fct (C^op) SetCat) (a b : SieveMatching g P)
  : Type
  := a ≈S b.

(** Reindexing the target exposes the selected fixed-base morphism.
    The comparison for composition leaves its values unchanged. *)

Section FamilyActions.

Context {U V W : FamC} (f : FamF U V) (g : FamF V W).

Definition selected_fiber_map : U →Fam V[f]S := fiber_map f.

Example fiber_composition (x : U) (a : U x)
  : fiber_map (fam_comp g f) x a = fiber_map g (f x) (fiber_map f x a)
  := eq_refl.

End FamilyActions.

From Cats Require Import
  Cat.FreeObject.Adjunction.

(** The general theorem does not install a chosen free-object structure. *)

Fail Definition unchosen_free_objects
  : HasFreeObj (@IdF SetCat)
  := ltac:(typeclasses eauto).

From Cats Require Import
  Cat.CCC.Functor
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.
From Cats.Set.Category Require Import CCC.

(** Bundled preservation does not select concrete cartesian or CCC functors
    merely by import. *)

Fail Definition unchosen_set_cartesian_fct
  : @CartFct SetCat SetCat SetCat_HasTerminal SetCat_HasProduct
  := ltac:(typeclasses eauto).
Fail Definition unchosen_set_ccc_fct
  : CCCFct SetCat_CCC SetCat_CCC
  := ltac:(typeclasses eauto).

(** Cartesian inheritance needs no chosen structures in the target. *)

Section BundledCartesianInference.
Context {C D : Cat} {TC : HasTerminal C} {PC : HasProduct C}
    (F : @CartFct C D TC PC).

Definition inferred_cartesian_preservation
  : IsCartF F
  := ltac:(typeclasses eauto).
End BundledCartesianInference.

(** A supplied CCC bundle supports both inherited interfaces and the
    existing curry theorem through its single functor coercion chain. *)

Section BundledCCCInference.
Context {C D : CCC} (F : CCCFct C D).

(** Packing preserves each component and the exponential comparison
    depends on exactly the supplied product preservation witness. *)

Example packed_ccc_terminal_witness (G : Fct C D) (H : IsCCCF G)
  : CartFct_preservesTerminal (CCCFctToCartFct (CCCFctOfIsCCCF G H))
    = IsCCCF_preservesTerminal H
  := eq_refl.

Example packed_ccc_product_witness (G : Fct C D) (H : IsCCCF G)
  : CartFct_preservesProduct (CCCFctToCartFct (CCCFctOfIsCCCF G H))
    = IsCCCF_preservesProduct H
  := eq_refl.

Example packed_ccc_exp_witness (G : Fct C D) (H : @IsCCCF C D G)
  : CCCFct_preservesExp (CCCFctOfIsCCCF G H) = IsCCCF_preservesExp H
  := eq_refl.

Definition inferred_ccc_preservation
  : @IsCCCF C D F
  := ltac:(typeclasses eauto).
Definition inferred_ccc_cartesian_preservation
  : IsCartF F
  := ltac:(typeclasses eauto).
Definition bundled_fct_curry {X Y Z : @Ob C} (f : Hom (Z × X) Y)
  : fct_exp_cmp F X Y ∘ fmap F (ƛ f) ≈
      ƛ (fmap F f ∘ fct_product_inv F Z X)
  := fct_curry F f.
End BundledCCCInference.

(** A relative CCC interface also supplies the cartesian interface without a
    bundled functor. Reassembly must preserve the product used by [fct_exp]. *)

Section RelativeCCCInference.
Context {C D : CCC} (F : Fct C D) `{HF : !IsCCCF F}.

Let cart : IsCartF F := ltac:(typeclasses eauto).

Example recovered_product
  : IsCartF_preservesProduct cart = IsCCCF_preservesProduct HF
  := eq_refl.

Example recovered_terminal
  : IsCartF_preservesTerminal cart = IsCCCF_preservesTerminal HF
  := eq_refl.

End RelativeCCCInference.
