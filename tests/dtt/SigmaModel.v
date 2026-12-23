From Stdlib Require Import Bool Logic.Eqdep_dec.
From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats.Set.Category Require Import CwF.
From Cats Require Import
  DTT.CwF
  DTT.Context.Section
  DTT.Context.Extension
  DTT.Sigma.
From CatsTests.dtt Require Import UnitModel.

(* Three supplied codes; the dependent second fiber is not constant. *)
Inductive Code := first_code | second_code | sum_code.
Definition code_dec (x y : Code) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Program Definition Codes : SetC := MakeSetC Code {|set_equiv := eq|}.
Definition Values (c : Code) : SetC :=
  match c with
  | first_code => BoolS
  | second_code => UnitFiber
  | sum_code => SigS BoolS Decode
  end.
Program Definition El : FamS Codes
  := MakeFamS Values
    {|transpS x y p :=
        match p in (_ = z) return (Values x →r Values z) with
        | eq_refl => id_resp
        end|}.
Next Obligation.
  assert (p = eq_refl) by (apply UIP_dec; exact code_dec).
  subst p. reflexivity.
Qed.
Next Obligation.
  destruct p, q.
  assert (r = eq_refl) by (apply UIP_dec; exact code_dec).
  subst r. reflexivity.
Qed.
Definition E := CodeTyTmF El.
Definition EC := CodeExtensions El.
Local Existing Instance EC.
Definition A : Ty E BoolS := @const_resp BoolS Codes first_code.
Definition S : Ty E BoolS := @const_resp BoolS Codes sum_code.
Program Definition B : Ty E (BoolS ▹[E] A) := MakeFunS_resp
  {|resp_func x := if x.2 then first_code else second_code|}.
(* B's code-equality witness must reduce: the dependent decoder consumes it. *)
Next Obligation.
  intros x y H. destruct x as [x a], y as [y b], H as [p q]. cbn in *.
  destruct p. cbn in q. destruct q. exact eq_refl.
Defined.

(* The actual decoded sum, not an assumed family of Sigma codes. *)
Definition split_data (x : BoolS ▹[E] S) : ((BoolS ▹[E] A) ▹[E] B).
Proof.
  destruct x as [x [a b]]. destruct a.
  - exact ((x; true); b).
  - exact ((x; false); b).
Defined.
Program Definition split_map : (BoolS ▹[E] S) →r ((BoolS ▹[E] A) ▹[E] B)
  := MakeFunS_resp {|resp_func := split_data|}.
Next Obligation.
  intros x y H. destruct x as [x [a b]], y as [y [a' b']], H as [p q].
  cbn in p. destruct p. cbn in q. destruct q as [r t].
  cbn in r. destruct r. destruct a.
  - unshelve eexists; [exists eq_refl; exact eq_refl|exact t].
  - unshelve eexists; [exists eq_refl; exact eq_refl|exact t].
Qed.
Definition join_data (x : (BoolS ▹[E] A) ▹[E] B) : (BoolS ▹[E] S).
Proof.
  destruct x as [[x a] b]. destruct a.
  - exact (x; (true; b)).
  - exact (x; (false; b)).
Defined.
Program Definition join_map : ((BoolS ▹[E] A) ▹[E] B) →r (BoolS ▹[E] S)
  := MakeFunS_resp {|resp_func := join_data|}.
Next Obligation.
  intros x y H. destruct x as [[x a] b], y as [[y a'] b'], H as [[p q] r].
  cbn in p. destruct p. cbn in q. destruct q.
  destruct a; exists eq_refl; exists eq_refl; exact r.
Qed.
Definition model_sigma : is_sigma_type E A S B.
Proof.
  unshelve refine ((split_map; (join_map; _)); _).
  - split.
    + intros [x [a b]]. destruct a; exists eq_refl; exists eq_refl; reflexivity.
    + intros [[x a] b]. destruct a.
      * unshelve eexists; [exists eq_refl; exact eq_refl|reflexivity].
      * unshelve eexists; [exists eq_refl; exact eq_refl|reflexivity].
  - intros [x [a b]]. destruct a; reflexivity.
Defined.

(* The first component varies with the context; the second really depends on it.
   Its explicit properness witness is transparent because B's decoding computes
   through that witness in the dependent second coordinate. *)
Program Definition a : Tm E BoolS A
  := MakeSectionS_resp (λ x, x) {|section_proper := _|}.
Next Obligation. destruct p. exact eq_refl. Defined.
Definition b_data (x : BoolS) : El[B[(a^Sec[E, A]).1]Ty[E]]S x.
Proof. destruct x; [exact false | exact true]. Defined.
Local Obligation Tactic := idtac.
Program Definition b : Tm E BoolS B[(a^Sec[E, A]).1]Ty[E]
  := MakeSectionS_resp b_data {|section_proper := _|}.
Next Obligation.
  intros x y p. destruct p. apply transpS_id.
Qed.
Local Obligation Tactic := cats_obligation.
Definition pair := sigma_pair E model_sigma a b.

Example pair_true_native : (pair true).1 = true.
Proof. reflexivity. Qed.
Example pair_false_native : (pair false).1 = false.
Proof. reflexivity. Qed.
Example second_true_native : (pair true).2 = false.
Proof. reflexivity. Qed.
Example second_false_native : (pair false).2 = true.
Proof. reflexivity. Qed.
Example fst_true_native : sigma_fst E model_sigma pair true = true.
Proof. reflexivity. Qed.
Example fst_false_native : sigma_fst E model_sigma pair false = false.
Proof. reflexivity. Qed.
Example snd_true_native : sigma_snd E model_sigma pair true = false.
Proof. reflexivity. Qed.
Example snd_false_native : sigma_snd E model_sigma pair false = true.
Proof. reflexivity. Qed.
Example beta_first : sigma_fst E model_sigma pair ≈S a.
Proof. exact (sigma_fst_β E model_sigma a b). Qed.
Example beta_coordinates
  : context_unpair_resp E B BoolS (sigma_split_resp E model_sigma pair).1
      ≈S ((a^Sec[E, A]).1; b).
Proof. exact (sigma_coordinates_β E model_sigma a b). Qed.
Example eta_term : sigma_join_resp E model_sigma
    (sigma_split_resp E model_sigma pair) ≈S pair.
Proof. apply sigma_η. Qed.
Example eta_coordinates : sigma_join_resp E model_sigma
    (sigma_pair_section E B (sigma_first_section E model_sigma pair)
      (sigma_snd E model_sigma pair)) ≈S pair.
Proof. apply sigma_reconstruct. Qed.
Example different_first_values : (pair false).1 <> (pair true).1.
Proof. change (false <> true). discriminate. Qed.
(* The false fiber has nontrivial Type-valued equality tokens, whereas the
   true fiber has ordinary Boolean equality and distinguishes its two values. *)
Example false_fiber_token : @carrier_equiv UnitFiber (pair false).2 false.
Proof. exact false. Defined.
Example true_fiber_separates : ~ ((pair true).2 = true).
Proof. change (false <> true). discriminate. Qed.

(* Another valid specified inverse has different native false-fiber values. *)
Definition join_alt_data (x : (BoolS ▹[E] A) ▹[E] B) : (BoolS ▹[E] S).
Proof.
  destruct x as [[x a] b]. destruct a.
  - exact (x; (true; b)).
  - exact (x; (false; negb b)).
Defined.
Program Definition join_alt : ((BoolS ▹[E] A) ▹[E] B) →r (BoolS ▹[E] S)
  := MakeFunS_resp {|resp_func := join_alt_data|}.
Next Obligation.
  intros [[x a] b] [[y a'] b'] [[p q] r].
  cbn in p. destruct p. cbn in q. destruct q. destruct a.
  - exists eq_refl. exists eq_refl. exact r.
  - exists eq_refl. exists eq_refl. exact true.
Qed.
Definition alternative_sigma : is_sigma_type E A S B.
Proof.
  unshelve refine ((split_map; (join_alt; _)); _).
  - split.
    + intros [x [a b]]. destruct a.
      * exists eq_refl. exists eq_refl. exact eq_refl.
      * exists eq_refl. exists eq_refl. exact false.
    + intros [[x a] b]. destruct a.
      * unshelve eexists; [exists eq_refl; exact eq_refl|exact eq_refl].
      * unshelve eexists; [exists eq_refl; exact eq_refl|exact false].
  - intros [x [a b]]. destruct a; reflexivity.
Defined.
Example selected_inverse_native
  : (sigma_pair E alternative_sigma a b false).2 = false.
Proof. reflexivity. Qed.
Example selected_inverses_differ
  : ~ @eq bool (sigma_pair E alternative_sigma a b false).2 (pair false).2.
Proof. change (false <> true). discriminate. Qed.
Example selected_pairs_equivalent
  : sigma_pair E alternative_sigma a b ≈S pair.
Proof.
  intros x. destruct x.
  - change (@SigEq BoolS Decode (true; false) (true; false)).
    exists eq_refl. exact eq_refl.
  - change (@SigEq BoolS Decode (false; false) (false; true)).
    exists eq_refl. exact true.
Qed.
