From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Cat
  Core
  Section.
From Cats.Set.Category Require Import Representable.
From Cats Require Import
  DTT.CwF
  DTT.Context.Extension
  DTT.Sigma
  DTT.SigmaRepresentation.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.

(* Nonconstant decoding, with distinct native inverses in the false fiber. *)
Definition generic := sigma_universal_pair E model_sigma.
Definition alternate_generic := sigma_universal_pair E alternative_sigma.
Definition recovered := sigma_type_of_universal_pair E generic.
Definition alternate_recovered := sigma_type_of_universal_pair E alternate_generic.
Definition forward_law := sigma_universal_pair_forward E model_sigma.
Definition inverse_law := sigma_universal_pair_inverse E model_sigma.
Definition alternate_forward_law := sigma_universal_pair_forward E alternative_sigma.
Definition alternate_inverse_law := sigma_universal_pair_inverse E alternative_sigma.
Definition generic_roundtrip := sigma_universal_pair_roundtrip E generic.
Definition alternate_roundtrip := sigma_universal_pair_roundtrip E alternate_generic.
Definition generic_square := context_universal_element_square E S generic.1 (fst generic.2).
Definition alternate_square := context_universal_element_square E S alternate_generic.1 (fst alternate_generic.2).
Definition pair_data : ContextPairS E S BoolS
  := (@id SetCat BoolS; symmetry (ty_sub_id E S) ▸[E] pair).
Definition universal_pair := (fst generic.2) BoolS pair_data.
Definition alternate_universal_pair := (fst alternate_generic.2) BoolS pair_data.
Definition pair_equations := this universal_pair.2.
Definition pair_unique := that universal_pair.2.

Example generic_base : generic.1.1 ((true; false); true) = true.
Proof. reflexivity. Qed.
Example generic_first : (generic.1.2 ((true; false); true)).1 = false.
Proof. reflexivity. Qed.
Example generic_second : (generic.1.2 ((true; false); true)).2 = true.
Proof. reflexivity. Qed.
Example alternate_second : (alternate_generic.1.2 ((true; false); true)).2 = false.
Proof. reflexivity. Qed.
Example true_fiber : (generic.1.2 ((true; true); false)).2 = false.
Proof. reflexivity. Qed.
Example selected_pair_base : (universal_pair.1 false).1.1 = false.
Proof. reflexivity. Qed.
Example selected_pair_first : (universal_pair.1 false).1.2 = false.
Proof. reflexivity. Qed.
Example selected_pair_second : (universal_pair.1 false).2 = true.
Proof. reflexivity. Qed.
Example alternate_selected_pair_second : (alternate_universal_pair.1 false).2 = true.
Proof. reflexivity. Qed.
Example recovered_inverse_second : (recovered.1.2.1 ((true; false); true)).2.2 = true.
Proof. reflexivity. Qed.
Example alternate_recovered_inverse_second : (alternate_recovered.1.2.1 ((true; false); true)).2.2 = false.
Proof. reflexivity. Qed.
Example distinct_generics : (generic.1.2 ((true; false); true)).2 <>
    (alternate_generic.1.2 ((true; false); true)).2.
Proof. change (true <> false). discriminate. Qed.

(* Real setoid rewriting through the universal presheaf action. *)
Example rewrite_roundtrip (h : Hom BoolS ((BoolS ▹[E] A) ▹[E] B))
  : (sigma_universal_pair E recovered).1[h]Pair[E, S] ≈S generic.1[h]Pair[E, S].
Proof. rewrite generic_roundtrip. reflexivity. Qed.

(* The designated false-fiber relation keeps independent Type-valued tokens. *)
Definition token_false : @carrier_equiv UnitFiber
    (generic.1.2 ((true; false); true)).2
    (alternate_generic.1.2 ((true; false); true)).2 := false.
Definition token_true : @carrier_equiv UnitFiber
    (generic.1.2 ((true; false); true)).2
    (alternate_generic.1.2 ((true; false); true)).2 := true.
Example tokens_distinct : token_false <> token_true.
Proof. change (false <> true). discriminate. Qed.

(* No evaluation of the supplied substitution-term pair is needed. *)
Section AbstractInput.
Variable v : ContextPairS E S BoolS.
Example native_mediator : ((fst generic.2) BoolS v).1
  = @comp SetCat BoolS (BoolS ▹[E] S) ((BoolS ▹[E] A) ▹[E] B)
      split_map ⟨v.1; v.2⟩[E, S].
Proof. reflexivity. Qed.
Example alternate_native_mediator : ((fst alternate_generic.2) BoolS v).1
  = @comp SetCat BoolS (BoolS ▹[E] S) ((BoolS ▹[E] A) ▹[E] B)
      split_map ⟨v.1; v.2⟩[E, S].
Proof. reflexivity. Qed.
End AbstractInput.
