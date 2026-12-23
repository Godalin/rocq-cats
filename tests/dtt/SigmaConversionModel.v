From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaConversion.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.
Definition first_boundary : A ≈S A := λ x, eq_refl.
Definition result_boundary : S ≈S S := λ x, eq_refl.
Definition second_boundary : B[first_boundary^Ext[E]]Ty[E] ≈S B := λ x, eq_refl.
Definition converted := sigma_type_conv E model_sigma first_boundary result_boundary second_boundary.
Definition forward_square := sigma_conversion_square E model_sigma first_boundary result_boundary second_boundary.
Definition inverse_square := sigma_conversion_inverse_square E model_sigma first_boundary result_boundary second_boundary.
Example kept_base : (converted.1.1 (true; (true; false))).1.1 = true.
Proof. reflexivity. Qed.
Example kept_first : (converted.1.1 (true; (true; false))).1.2 = true.
Proof. reflexivity. Qed.
Example inverse_first : (converted.1.2.1 ((true; true); false)).2.1 = true.
Proof. reflexivity. Qed.
Definition pair_square := sigma_type_conv_pair E model_sigma first_boundary result_boundary second_boundary
  (context_proj E B) (context_var E B).
Definition alternate := sigma_type_conv E alternative_sigma first_boundary result_boundary second_boundary.
Definition alternate_square := sigma_conversion_square E alternative_sigma first_boundary result_boundary second_boundary.
Example alternate_inverse_value : (alternate.1.2.1 ((true; false); true)).2.2 = false.
Proof. reflexivity. Qed.

(* Native code flags differ; equality keeps the underlying code plus a Type token.
   Decoding reuses the original family through a respectful forgetful map. *)
From Cats.Set.Category Require Import CwF.
Program Definition AliasCodes : SetC
  := MakeSetC (bool * Code)%type
    {|set_equiv x y := ((snd x = snd y) * bool)%type|}.
Next Obligation.
  split.
  - intros x. exact (eq_refl, false).
  - intros x y [p b]. exact (eq_sym p, negb b).
  - intros x y z [p b] [q c]. exact (eq_trans p q, xorb b c).
Defined.
Program Definition forget : AliasCodes →r Codes
  := MakeFunS_resp {|resp_func := snd; resp_proper := λ x y H, fst H|}.
Program Definition tag (b : bool) : Codes →r AliasCodes
  := MakeFunS_resp {|resp_func c := (b, c); resp_proper := λ x y H, (H, b)|}.
Definition AliasEl := El[forget]S.
Definition F := CodeTyTmF AliasEl.
Definition FC := CodeExtensions AliasEl.
Local Existing Instance FC.
Definition A0 : Ty F BoolS := tag false ∘r A.
Definition A1 : Ty F BoolS := tag true ∘r A.
Definition S0 : Ty F BoolS := tag false ∘r S.
Definition S1 : Ty F BoolS := tag true ∘r S.
Program Definition B0 : Ty F (BoolS ▹[F] A0)
  := MakeFunS_resp
    {|resp_func x := (false, B x)
     ; resp_proper x y H := (func_proper B x y H, false)|}.
Program Definition B1 : Ty F (BoolS ▹[F] A1)
  := MakeFunS_resp
    {|resp_func x := (true, B x)
     ; resp_proper x y H := (func_proper B x y H, true)|}.
Program Definition alias_split : (BoolS ▹[F] S0) →r (BoolS ▹[F] A0 ▹[F] B0)
  := MakeFunS_resp
    {|resp_func x := split_map x; resp_proper := func_proper split_map|}.
Program Definition alias_join : (BoolS ▹[F] A0 ▹[F] B0) →r (BoolS ▹[F] S0)
  := MakeFunS_resp
    {|resp_func x := join_map x; resp_proper := func_proper join_map|}.
Definition alias_candidate : is_sigma_type F A0 S0 B0.
Proof.
  unshelve refine ((alias_split; (alias_join; _)); _).
  - exact model_sigma.1.2.2.
  - exact model_sigma.2.
Defined.
Definition e_first : A1 ≈S A0 := λ x, (eq_refl, true).
Definition e_result : S1 ≈S S0 := λ x, (eq_refl, false).
Definition e_second : B0[e_first^Ext[F]]Ty[F] ≈S B1 := λ x, (eq_refl, true).
Definition aliases_converted := sigma_type_conv F alias_candidate e_first e_result e_second.
Example first_code_flag_old : fst (A0 true) = false.
Proof. reflexivity. Qed.
Example first_code_flag_new : fst (A1 true) = true.
Proof. reflexivity. Qed.
Example result_code_flag_old : fst (S0 true) = false.
Proof. reflexivity. Qed.
Example result_code_flag_new : fst (S1 true) = true.
Proof. reflexivity. Qed.
Example first_token : snd (e_first true) = true.
Proof. reflexivity. Qed.
Example result_token : snd (e_result true) = false.
Proof. reflexivity. Qed.
Example second_token : snd (e_second (true; true)) = true.
Proof. reflexivity. Qed.
Definition aliases_square := sigma_conversion_square F alias_candidate e_first e_result e_second.
Definition aliases_inverse_square := sigma_conversion_inverse_square F alias_candidate e_first e_result e_second.
Example aliases_base_native : (aliases_converted.1.1 (true; (true; false))).1.1 = true.
Proof. reflexivity. Qed.
Example aliases_first_native : (aliases_converted.1.1 (true; (true; false))).1.2 = true.
Proof. reflexivity. Qed.
Definition aliases_pair_square := sigma_type_conv_pair F alias_candidate e_first e_result e_second
  (context_proj F B1) (context_var F B1).

(* A first-presentation iso need not be obtained from a type-code equality.
   A supplied unit code gives the extra second fiber of this consumer. *)
From Cats.Set.Category Require Import UnitTypes.
From Cats Require Import
  DTT.Unit
  DTT.SigmaComparison.
Definition extra : Ty E (BoolS ▹[E] S) := @const_resp _ Codes second_code.
Definition extra_unit := @chosen_unit_type SetCat E (CodeUnitTypes El second_code false unique0) (BoolS ▹[E] S).
Definition large_candidate : is_sigma_type E S S extra.
Proof.
  unshelve refine ((iso_symm (context_proj E extra; unit_type_proj_iso E extra_unit)); _).
  change ((context_proj E S ∘ context_proj E extra) ∘ (unit_type_proj_iso E extra_unit).1
    ≈ context_proj E S).
  transitivity (context_proj E S ∘ (context_proj E extra ∘ (unit_type_proj_iso E extra_unit).1)).
  - apply comp_assoc.
  - transitivity (context_proj E S ∘ id).
    + apply comp_l. exact (snd (unit_type_proj_iso E extra_unit).2).
    + apply comp_id_r.
Defined.
Definition first_map := sigma_context_iso E alternative_sigma model_sigma.
Definition first_map_base := sigma_context_base E alternative_sigma model_sigma.
Definition changed_first := sigma_type_first_iso E large_candidate first_map.1 first_map.2 first_map_base.
Definition changed_first_square := sigma_first_square E large_candidate first_map.1 first_map.2.
Example changed_first_base_native : (changed_first.1.1 (true; (false; true))).1.1 = true.
Proof. reflexivity. Qed.
Example retained_specified_first_inverse : (changed_first.1.1 (true; (false; true))).1.2.2 = false.
Proof. reflexivity. Qed.
Definition changed_first_pair := @sigma_first_pair SetCat E EC BoolS S S S extra
  large_candidate first_map.1 first_map.2 first_map_base.
Example distinct_native_codes : A0 true <> A1 true.
Proof. discriminate. Qed.
Definition e_first_alt : A1 ≈S A0 := λ x, (eq_refl, false).
Definition e_result_alt : S1 ≈S S0 := λ x, (eq_refl, true).
Definition e_second_alt : B0[e_first_alt^Ext[F]]Ty[F] ≈S B1 := λ x, (eq_refl, false).
Definition aliases_alternative := sigma_type_conv F alias_candidate e_first_alt e_result_alt e_second_alt.
Example alternative_first_token : snd (e_first_alt true) = false.
Proof. reflexivity. Qed.
Definition boundary_choice_comparison := sigma_context_iso F aliases_converted aliases_alternative.
Definition boundary_choice_base := sigma_context_base F aliases_converted aliases_alternative.
