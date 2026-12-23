From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaElimination
  DTT.SigmaSubstitution
  DTT.SigmaEliminationSubstitution.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.

(* The motive changes decoded fibers with the first sum coordinate. *)
Definition motive : Ty E (BoolS ▹[E] S)
  := B[context_proj E B ∘ split_map]Ty[E].
Definition value : Tm E (BoolS ▹[E] S) motive
  := ty_sub_comp E (context_proj E B) split_map B ▸[E]
      (context_var E B)[split_map]Tm[E].
Definition branch := value[model_sigma.1.2.1]Tm[E].
Definition boundary := sigma_elim_sub_boundary E Neg model_sigma motive.
Definition transported := sigma_elim_branch_sub_resp E Neg model_sigma motive boundary branch.
Definition target := sigma_elim_resp E (sigma_type_sub E Neg model_sigma)
  motive[Neg^+[E, S]]Ty[E] transported.
Example different_codes_true : motive (true; (true; false)) = first_code.
Proof. reflexivity. Qed.
Example different_codes_false : motive (true; (false; true)) = second_code.
Proof. reflexivity. Qed.
Example original_value_true : value (true; (true; false)) = false.
Proof. reflexivity. Qed.
Example original_value_false : value (true; (false; true)) = true.
Proof. reflexivity. Qed.
Definition actual_naturality := sigma_elim_sub E Neg model_sigma motive boundary branch.
Definition true_fiber_value := actual_naturality (true; (true; false)).
Definition false_fiber_value := actual_naturality (true; (false; true)).

(* The boundary argument remains caller data, not a required proof identity. *)
Definition supplied_boundary
  (e : motive[Neg^+[E, S]]Ty[E][(sigma_type_sub E Neg model_sigma).1.2.1]Ty[E]
    ≈S motive[model_sigma.1.2.1]Ty[E][(Neg^+[E, A])^+[E, B]]Ty[E])
  := sigma_elim_sub E Neg model_sigma motive e branch.

From Cats.Set Require Import Constant.
From Cats.Set.Category Require Import CwF.
From Cats Require Import DTT.Context.Isomorphism.
From CatsTests.dtt Require Import CompositionTransport.
Definition TokenEl := ConstFamS Tokens BoolS.
Definition TT := CodeTyTmF TokenEl.
Definition code : Ty TT BoolS := @const_resp BoolS Tokens tt.
Definition i : BoolS →r BoolS := id_resp.
Definition inv_law : (i ∘r i) ≈f i := λ x, eq_refl.
Definition square_law : (i ∘r i) ≈f (i ∘r i) := λ x, eq_refl.
Program Definition token_branch : Tm TT BoolS code[i]Ty[TT]
  := MakeSectionS_resp (λ x, x) {|section_proper := _|}.
Next Obligation. exact p. Qed.
Definition e_false : code[i]Ty[TT][i]Ty[TT] ≈S code[i]Ty[TT][i]Ty[TT] := λ x, false.
Definition e_true : code[i]Ty[TT][i]Ty[TT] ≈S code[i]Ty[TT][i]Ty[TT] := λ x, true.
Example boundary_false_native : e_false true = false.
Proof. reflexivity. Qed.
Example boundary_true_native : e_true true = true.
Proof. reflexivity. Qed.
Example distinct_boundaries : e_false true <> e_true true.
Proof. discriminate. Qed.
Definition false_token_square := tm_sub_retract_square TT i i inv_law inv_law
  i i inv_law inv_law i i square_law code e_false token_branch.
Definition true_token_square := tm_sub_retract_square TT i i inv_law inv_law
  i i inv_law inv_law i i square_law code e_true token_branch.
Example false_converted_native : (symmetry e_false ▸[TT] token_branch[i]Tm[TT]) true = true.
Proof. reflexivity. Qed.
Example true_converted_native : (symmetry e_true ▸[TT] token_branch[i]Tm[TT]) true = true.
Proof. reflexivity. Qed.
