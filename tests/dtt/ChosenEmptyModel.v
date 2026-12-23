From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  DTT.CwF
  DTT.Context.Conversion
  DTT.Empty.
From Cats.Set.Category Require Import
  Core
  EmptyTypes.
From Cats.Set.Fam Require Import Core.
From CatsTests.dtt Require Import UnitModel EmptyTypeModel.

Local Existing Instance EC.
Definition chosen := CodeEmptyTypes EmptyDecode false (λ x, match x with end).
Local Existing Instance chosen.

Example chosen_code_native : EmptyTy E BoolS true = false.
Proof. reflexivity. Qed.
Example stability_native (σ : BoolS →r BoolS) (x : BoolS)
  : empty_ty_sub E σ x = eq_refl.
Proof. reflexivity. Qed.
Example kept_initiality (Γ : SetC)
  : empty_context_initial E Γ
      = code_empty_type EmptyDecode false (λ x, match x with end) Γ.
Proof. reflexivity. Qed.
Example kept_elimination
  : chosen_empty_elim E BoolS B = empty_elim E (empty_context_initial E BoolS) B.
Proof. reflexivity. Qed.
Example candidate_after_substitution : is_empty_type E (EmptyTy E BoolS)[Neg]Ty[E].
Proof. exact (chosen_empty_type_sub E Neg). Defined.
Example projection_square
  : (context_proj E (EmptyTy E BoolS) ∘r empty_context_map E Neg)
      ≈f (Neg ∘r context_proj E (EmptyTy E BoolS)).
Proof. exact (empty_context_map_proj E (Γ := BoolS) (Δ := BoolS) Neg). Qed.
Example identity_map
  : empty_context_map E (@id_resp BoolS) ≈f (@id_resp (BoolS ▹[E] A)).
Proof. exact (empty_context_map_id E BoolS). Qed.
Example composite_map
  : empty_context_map E (Neg ∘r Neg)
      ≈f (empty_context_map E Neg ∘r empty_context_map E Neg).
Proof. exact (empty_context_map_comp E (Γ := BoolS) (Δ := BoolS) (Θ := BoolS) Neg Neg). Qed.
Example projection_equiv (k : (BoolS ▹[E] A) →r (BoolS ▹[E] A))
    (H : empty_context_map E Neg ≈f k)
  : (context_proj E A ∘r k) ≈f (Neg ∘r context_proj E A).
Proof.
  intros x.
  transitivity (context_proj E A (empty_context_map E Neg x)).
  - exact (func_proper (context_proj E A) (k x)
      (empty_context_map E Neg x) (symmetry (H x))).
  - exact (empty_context_map_proj E (Γ := BoolS) (Δ := BoolS) Neg x).
Qed.
Example operation_equiv (σ τ : BoolS →r BoolS)
    (H : (σ : BoolS →S BoolS) ≈S τ)
  : empty_context_map E σ ≈f empty_context_map E τ.
Proof.
  exact (@empty_context_map_proper _ E EC chosen BoolS BoolS σ τ H).
Qed.
Example elimination_substitution
  : (chosen_empty_elim E BoolS B)[empty_context_map E Neg]Tm[E]
      ≈S chosen_empty_elim E BoolS B[empty_context_map E Neg]Ty[E].
Proof. apply chosen_empty_elim_sub. Qed.
Example conversion_candidate (e : A ≈S A) : is_empty_type E A.
Proof. exact (empty_type_conv E e H0). Defined.
Example conversion_keeps_arrow (e : A ≈S A) (X : SetC)
  : (empty_type_conv E e H0 X).1 = ((H0 X).1 ∘r (symmetry e)^Ext[E]).
Proof. reflexivity. Qed.

From Cats.Set.Category Require Import
  Initial
  CwF.
From CatsTests.dtt Require Import CompositionTransport.

(* Stability is selected Type-valued data, even when the code is fixed. *)
Definition TokenDecode := ConstFamS Tokens EmptyS.
Definition TE := CodeTyTmF TokenDecode.
Definition TEC := CodeExtensions TokenDecode.
Local Existing Instance TEC.
Program Definition TokenEmptyChoice (b : bool) : HasEmptyType TE
  := {|EmptyTy Γ := @const_resp Γ Tokens tt
      ; empty_ty_sub Γ Δ σ := λ δ, b
      ; empty_context_initial Γ :=
          code_empty_type TokenDecode tt (λ x, match x with end) Γ|}.

Example selected_token_false
  : @empty_ty_sub _ TE TEC (TokenEmptyChoice false)
      BoolS BoolS (@id_resp BoolS) true = false.
Proof. reflexivity. Qed.
Example selected_token_true
  : @empty_ty_sub _ TE TEC (TokenEmptyChoice true)
      BoolS BoolS (@id_resp BoolS) true = true.
Proof. reflexivity. Qed.
Example selected_tokens_differ
  : @empty_ty_sub _ TE TEC (TokenEmptyChoice false)
      BoolS BoolS (@id_resp BoolS) true
      <> @empty_ty_sub _ TE TEC (TokenEmptyChoice true)
        BoolS BoolS (@id_resp BoolS) true.
Proof. discriminate. Qed.

From Cats Require Import Cat.Natural.
Example functor_keeps_map
  : @fmap _ _ (EmptyContextF E) BoolS BoolS Neg = empty_context_map E Neg.
Proof. reflexivity. Qed.
Example projection_keeps_map
  : nt (EmptyProjectionN E) BoolS = context_proj E A.
Proof. reflexivity. Qed.
