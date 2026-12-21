From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Comparison
  Cat.Functor.Exponential
  Cat.CCC.Functor
  Cat.Gluing.ChangeCCC
  Cat.Pullback
  Instance.Set.Core
  Instance.Set.Product
  Instance.Set.Exponential
  Instance.Set.Pullback
  Instance.Set.Terminal
  Instance.Bool.Group
  STLC.Comparison.
From CatsTests.gluing Require Import Gluing GluingChangeExponential.

(** * Explicit Cartesian Closed Reader Model Change

    The boundary reverses a Boolean environment. Source exponentials use
    ordinary setoid pullbacks; target exponentials use different vertices
    with an ignored Boolean tag, chosen true by their universal mediator.
    Observe both choices through the complete Minks preservation package. *)

(** No global exponential or pullback choice is installed by the theory. *)

Fail Definition automatic_change_ccc_pullbacks : HasPullback SetCat
  := ltac:(typeclasses eauto).

(** ** A Different Target Pullback Choice

    Add an ignored carrier coordinate to any setoid. Projection and the
    inclusion with tag true are inverse in specified equality. Transport
    the original pullback universal property along that isomorphism. *)

Program Definition ExpChoiceS (S : SetC) : SetC
  := MakeSetC (S * bool)%type
    {|set_equiv x y := fst x ≈S fst y
    |}.
Next Obligation.
  split.
  - intros x. reflexivity.
  - intros x y H. symmetry. exact H.
  - intros x y z H J. etransitivity; eassumption.
Defined.

Program Definition exp_choice_forget (S : SetC) : ExpChoiceS S →r S
  := MakeFunS_resp {|resp_func x := fst x|}.
Next Obligation. intros x y H. exact H. Defined.

Program Definition exp_choice_include (S : SetC) : S →r ExpChoiceS S
  := MakeFunS_resp {|resp_func x := (x, true)|}.
Next Obligation. intros x y H. exact H. Defined.

Definition exp_choice_iso (S : SetC)
  : @is_iso SetCat _ _ (exp_choice_forget S).
Proof.
  exists (exp_choice_include S). split.
  - intros x. change (fst x ≈S fst x). reflexivity.
  - intros x. change (x ≈S x). reflexivity.
Defined.

Section ReaderCCCF.
Local Existing Instance SetCat_HasExponential.
Local Existing Instance SetCat_HasPullback.

(** Select the ordinary family only for the source. *)

Definition ReaderSourcePullbacks
  := GluingExpPullback ExpChangeReaderF exp_change_reader_products.

(** The target independently chooses an isomorphic tagged vertex. *)

Definition ReaderTargetPullbacks (X Y : Gluing ExpChangeReaderF)
  : ∃ E : SetC,
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (ExpChangeReaderF ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result ExpChangeReaderF X Y)
        (gluing_exp_base ExpChangeReaderF exp_change_reader_products X Y) E p q.
Proof.
  pose (pb := ReaderSourcePullbacks X Y).
  exists (ExpChoiceS pb.1), (pb.2.1 ∘ exp_choice_forget pb.1),
    (pb.2.2.1 ∘ exp_choice_forget pb.1).
  exact (pullback_iso (C := SetCat) (exp_choice_forget pb.1) (exp_choice_iso pb.1)
    (reflexivity _) (reflexivity _) pb.2.2.2).
Defined.

(** Identity endpoint change preserves each supplied pullback directly. *)

Definition reader_ccc_image (X Y : Gluing ExpChangeReaderF)
  : is_pullback
      (fmap (@IdF SetCat) (gluing_exp_result ExpChangeReaderF X Y))
      (fmap (@IdF SetCat)
        (gluing_exp_base ExpChangeReaderF exp_change_reader_products X Y))
      (ReaderSourcePullbacks X Y).1
      (fmap (@IdF SetCat) (ReaderSourcePullbacks X Y).2.1)
      (fmap (@IdF SetCat) (ReaderSourcePullbacks X Y).2.2.1)
  := (ReaderSourcePullbacks X Y).2.2.2.

(** The two cospan boundary inverses are uniform over arbitrary glued
    objects; the nonidentity Reader reversal is retained. *)

Definition reader_ccc_right (X Y : Gluing ExpChangeReaderF)
  := gluing_change_exp_right_iso IdF IdF ExpChangeSwapN
      (λ A B, product_universal) X Y
      (exp_change_swap_iso ((comma_right_ob Y ^ comma_right_ob X)%ob))
      (exp_change_identity_comparison (comma_right_ob X) (comma_right_ob Y)).

Definition reader_ccc_tip (X Y : Gluing ExpChangeReaderF)
  := gluing_change_exp_tip_iso IdF IdF ExpChangeSwapN
      (λ A B, product_universal) X Y
      (exp_change_swap_iso (comma_right_ob Y))
      (exp_change_identity_comparison (comma_left_ob X)
        (ExpChangeReaderF (comma_right_ob Y))).

(** Both complete CCCs retain their own chosen pullback family. *)

Definition ReaderSourceCCC
  := Gluing_CCC ExpChangeReaderF exp_change_reader_products ReaderSourcePullbacks.

Definition ReaderTargetCCC
  := Gluing_CCC ExpChangeReaderF exp_change_reader_products ReaderTargetPullbacks.

(** Even with both CCC choices, preservation remains an explicit input. *)

Fail Definition automatic_reader_change_closed
  : @IsCCCF ReaderSourceCCC ReaderTargetCCC
      (GluingChangeF IdF IdF ExpChangeSwapN)
  := ltac:(typeclasses eauto).

(** Enable the relative witness explicitly; importing the theory alone
    does not select this model change or either CCC. *)

Definition reader_change_closed
  : @IsCCCF ReaderSourceCCC ReaderTargetCCC
      (GluingChangeF IdF IdF ExpChangeSwapN)
  := GluingChange_IsCCCF IdF IdF ExpChangeSwapN
      exp_change_reader_products exp_change_reader_products
      (λ A B, product_universal) (λ A B, product_universal)
      ReaderSourcePullbacks reader_ccc_image
      (λ X Y, exp_change_identity_comparison (comma_left_ob X) (comma_left_ob Y))
      reader_ccc_right reader_ccc_tip
      (λ X Y, exp_change_identity_comparison (comma_right_ob X) (comma_right_ob Y))
      ReaderTargetPullbacks terminal_universal (exp_change_swap_iso UnitS).

(** The bundled value uses exactly the selected relative components. *)

Definition ReaderChangeCCCF : CCCFct ReaderSourceCCC ReaderTargetCCC
  := GluingChangeCCCF IdF IdF ExpChangeSwapN
      exp_change_reader_products exp_change_reader_products
      (λ A B, product_universal) (λ A B, product_universal)
      ReaderSourcePullbacks reader_ccc_image
      (λ X Y, exp_change_identity_comparison (comma_left_ob X) (comma_left_ob Y))
      reader_ccc_right reader_ccc_tip
      (λ X Y, exp_change_identity_comparison (comma_right_ob X) (comma_right_ob Y))
      ReaderTargetPullbacks terminal_universal (exp_change_swap_iso UnitS).

(** The complete constructor retains precisely the selected components. *)

Example reader_closed_selected_components
  : CCCFctToIsCCCF ReaderChangeCCCF = reader_change_closed
  := eq_refl.

(** Inspect the actual selected exponential comparison via the packed
    functor, rather than a hand-written map between candidate vertices. *)

Definition reader_closed_comparison
  := fct_exp_cmp ReaderChangeCCCF ExpChangeProbe ExpChangeProbe.

Definition reader_closed_inverse
  := (fct_exp (PreservesExp := CCCFct_preservesExp ReaderChangeCCCF)
      ExpChangeProbe ExpChangeProbe).1.

(** The canonical comparison lands in the independent target choice. *)

Example reader_closed_target_tag
  : snd (comma_left reader_closed_comparison ExpChangePoint) = true.
Proof. reflexivity. Qed.

(** The specified inverse recovers the source function at a concrete
    input, after receiving a point of the independently chosen target. *)

Example reader_closed_inverse_value
  : (comma_left reader_closed_inverse
      (comma_left reader_closed_comparison ExpChangePoint)).1
      (3%nat, false) = (3%nat, false).
Proof. reflexivity. Qed.

(** The boundary remains the observable environment reversal after
    passing through the complete CCC functor. *)

Example reader_closed_boundary
  : comma_arrow (ReaderChangeCCCF ExpChangeProbe)
      (3%nat, false) true = (3%nat, false).
Proof. reflexivity. Qed.

(** The inverse also accepts a natively different target tag. *)

Example reader_closed_inverse_other_tag
  : (comma_left reader_closed_inverse
      (fst (comma_left reader_closed_comparison ExpChangePoint), false)).1
      (3%nat, false) = (3%nat, false).
Proof. reflexivity. Qed.

(** Both inverse laws are read through the selected Minks component. *)

Lemma reader_closed_inverse_l
  : reader_closed_inverse ∘ reader_closed_comparison ≈ id.
Proof.
  exact (fst (fct_exp (PreservesExp := CCCFct_preservesExp ReaderChangeCCCF)
    ExpChangeProbe ExpChangeProbe).2).
Qed.

Lemma reader_closed_inverse_r
  : reader_closed_comparison ∘ reader_closed_inverse ≈ id.
Proof.
  exact (snd (fct_exp (PreservesExp := CCCFct_preservesExp ReaderChangeCCCF)
    ExpChangeProbe ExpChangeProbe).2).
Qed.

(** Actual setoid rewriting works without comparing the two target tags
    or reducing the stored inverse-law fields. *)

Example reader_closed_actual_rewrite
  : reader_closed_comparison ∘ (reader_closed_inverse ∘ reader_closed_comparison)
      ≈ reader_closed_comparison.
Proof. rewrite reader_closed_inverse_l, comp_id_r. reflexivity. Qed.

(** Use the original evaluation and contextual curry laws through the
    complete CCC functor, with the two independently chosen exponentials. *)

Definition reader_closed_eval_law
  := fct_eval ReaderChangeCCCF ExpChangeProbe ExpChangeProbe.

Example reader_closed_curry_law {Z : ReaderSourceCCC}
    (f : @Hom ReaderSourceCCC
      (@Prod _
        (CartCat_hasProduct ReaderSourceCCC) Z ExpChangeProbe)
      ExpChangeProbe)
  : reader_closed_comparison ∘ fmap ReaderChangeCCCF
      (@Cats.Cat.Exponential.Core.curry ReaderSourceCCC _
        (CCC_hasExponential ReaderSourceCCC) _ _ _ f) ≈
      @Cats.Cat.Exponential.Core.curry ReaderTargetCCC _
        (CCC_hasExponential ReaderTargetCCC) _ _ _
        (fmap ReaderChangeCCCF f ∘ fct_product_inv ReaderChangeCCCF Z ExpChangeProbe).
Proof. exact (fct_curry ReaderChangeCCCF f). Qed.

(** The actual STLC interpretation composes with this model change.
    Its function-type comparison therefore consumes the new chosen inverse. *)

Definition ReaderSyntaxF
  := ReaderChangeCCCF ∘F (@TypeInterpretF unit ReaderSourceCCC
      (λ _, ExpChangeProbe)).

Definition reader_syntax_closed
  : @IsCCCF (TyCat_CCC unit) ReaderTargetCCC ReaderSyntaxF
  := @CompF_IsCCCF (TyCat_CCC unit) ReaderSourceCCC ReaderTargetCCC
      _ ReaderChangeCCCF
      (@TypeInterpretF_IsCCCF unit ReaderSourceCCC (λ _, ExpChangeProbe))
      (CCCFctToIsCCCF ReaderChangeCCCF).

Definition reader_syntax_function_compare
  := @type_compare unit ReaderTargetCCC ReaderSyntaxF reader_syntax_closed
      (λ _, ReaderChangeCCCF ExpChangeProbe) (λ _, iso_refl)
      (ty_arr (ty_base tt) (ty_base tt)).

(** The STLC function comparison reaches the original source value. *)

Example reader_syntax_function_computes
  : (comma_left reader_syntax_function_compare.1
      (comma_left reader_closed_comparison ExpChangePoint)).1
      (3%nat, false) = (3%nat, false).
Proof. reflexivity. Qed.

(** A different ignored tag is not native equality of target points. *)

Fail Example reader_closed_target_is_original_tag
  : snd (comma_left reader_closed_comparison ExpChangePoint) = false
  := eq_refl.

(** The complete package preserves each supplied Type equality token.
    Primitive projections through composition must inspect no rewrite-generated
    transport witness; both Boolean choices remain observable. *)

Example reader_closed_inverse_false_token
  : snd (func_proper (comma_right reader_closed_inverse)
      id_resp id_resp (λ x, (eq_refl, false)) (3%nat, false)) = false
  := eq_refl.
Example reader_closed_inverse_true_token
  : snd (func_proper (comma_right reader_closed_inverse)
      id_resp id_resp (λ x, (eq_refl, true)) (3%nat, false)) = true
  := eq_refl.

End ReaderCCCF.
