From Stdlib Require Import Eqdep_dec Bool.
From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Section.
From Cats.Set.Category Require Import
  Core
  Initial
  CwF
  EmptyTypes.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Section
  DTT.Context.Pullback
  DTT.Context.Initial
  DTT.Empty.
From CatsTests.dtt Require Import UnitModel.

(* The actual code family has an empty code and a nonempty Boolean code. *)
Definition EmptyFiber (b : bool) : SetC := if b then BoolS else EmptyS.
Program Definition EmptyDecode : FamS BoolS
  := MakeFamS EmptyFiber
    {|transpS x y p :=
        match p in (_ = z) return (EmptyFiber x →r EmptyFiber z) with
        | eq_refl => id_resp
        end|}.
Next Obligation.
  assert (H : p = eq_refl) by (apply UIP_dec; exact bool_dec).
  rewrite H. reflexivity.
Qed.
Next Obligation.
  destruct p, q.
  assert (H : r = eq_refl) by (apply UIP_dec; exact bool_dec).
  rewrite H. reflexivity.
Qed.
Definition E := CodeTyTmF EmptyDecode.
Definition EC := CodeExtensions EmptyDecode.
Local Existing Instance EC.
Definition A : Ty E BoolS := @const_resp BoolS BoolS false.
Definition H0 : is_empty_type E A
  := code_empty_type EmptyDecode false (λ x, match x with end) BoolS.
Definition B : Ty E (BoolS ▹[E] A) := @const_resp _ BoolS true.
Definition eliminated : Tm E (BoolS ▹[E] A) B := empty_elim E H0 B.

Example unique_elimination (t : Tm E (BoolS ▹[E] A) B)
  : t ≈S eliminated.
Proof. apply empty_elim_unique. Qed.
Example arbitrary_boundary (e : B ≈S B)
  : e ▸[E] eliminated ≈S eliminated.
Proof. apply empty_elim_conv. Qed.
Example actual_rewrite (t u : Tm E (BoolS ▹[E] A) B) (H : t ≈S u)
  : t ≈S eliminated.
Proof. rewrite H. apply empty_elim_unique. Qed.
Example keeps_universal_arrow
  : (initial_context_section E H0 B).1
      = (H0 ((BoolS ▹[E] A) ▹[E] B)).1.
Proof. reflexivity. Qed.
Example empty_context_really_empty (x : BoolS ▹[E] A) : Empty_set.
Proof. exact x.2. Defined.
Example nonempty_code_has_value : EmptyDecode true := true.
Example nonempty_motive_values_differ : (true : EmptyDecode true) <> false.
Proof. discriminate. Qed.

(* A nonempty Boolean context cannot satisfy the same initiality property. *)
Lemma bool_not_initial : is_initial (C := SetCat) BoolS → Empty_set.
Proof.
  intros H.
  pose (f := @const_resp BoolS BoolS false).
  pose (g := @const_resp BoolS BoolS true).
  assert (K : (f : BoolS →S BoolS) ≈S g).
  { transitivity (H BoolS).1.
    - exact (that (H BoolS).2 f I).
    - symmetry. exact (that (H BoolS).2 g I). }
  specialize (K true). discriminate K.
Qed.

(* This substitution receives a fresh explicit empty-code witness. *)
Definition Hsub : is_empty_type E A[Neg]Ty[E]
  := code_empty_type EmptyDecode false (λ x, match x with end) BoolS.
Example canonical_substitution
  : eliminated[Neg^+[E, A]]Tm[E]
      ≈S empty_elim E Hsub B[Neg^+[E, A]]Ty[E].
Proof. apply empty_elim_sub. Qed.
