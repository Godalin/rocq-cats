From Cats Require Import
  Cat.Core
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.Transport
  Cat.Functor.Exponential
  Cat.Gluing.ChangeExponentialImage
  Cat.Natural
  Cat.Pullback.
From Cats.Set.Category Require Import
  Core
  Product
  Exponential
  Pullback.
From Cats Require Import Data.Bool.Group.
From CatsTests.gluing Require Import
  Gluing
  GluingChangeExponential.

(** * Actual Exponential Images under Gluing Model Change

    Check the weak maps before inverse/pullback hypotheses and the image
    universal property at independent category sizes. The concrete Reader
    boundary reverses its environment; a second inverse representative
    makes the chosen base inverse observable in the actual image mediator. *)

(** ** IncreasingImageBounds

    Fix all four categories at independent object, Hom, equality and law
    levels in this strict order. Chosen structures remain separate inputs. *)

Section IncreasingImageBounds.
Universes o0 h0 e0 l0 o1 h1 e1 l1 o2 h2 e2 l2 o3 h3 e3 l3.
Constraint h0 < e0, e0 < o0, o0 < l0, l0 < e1.
Constraint e1 < h1, h1 < o1, o1 < l1, l1 < h2.
Constraint h2 < e2, e2 < o2, o2 < l2, l2 < e3.
Constraint e3 < h3, h3 < o3, o3 < l3.
Context {C : Cat@{o0 h0 e0 l0 l0}} {D : Cat@{o1 h1 e1 l1 l1}}.
Context {C' : Cat@{o2 h2 e2 l2 l2}} {D' : Cat@{o3 h3 e3 l3 l3}}.
Context {F : Fct C D} {F' : Fct C' D'}.
Context (H : Fct C C') (K : Fct D D').
Context (α : (K ∘F F) ⇒ (F' ∘F H)).
Context {PC : HasProduct C} {EC : HasExponential PC}
    {PD : HasProduct D} {ED : HasExponential PD}
    {PC' : HasProduct C'} {EC' : HasExponential PC'}
    {PD' : HasProduct D'} {ED' : HasExponential PD'}.
Context (source : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (interpretation : ∀ A B : C',
    is_product (F' A) (F' B) (F' ((A × B)%ob)) (fmap F' π1) (fmap F' π2)).
Context (base : ∀ A B : C,
    is_product (H A) (H B) (H ((A × B)%ob)) (fmap H π1) (fmap H π2)).
Context (target : ∀ U V : D,
    is_product (K U) (K V) (K ((U × V)%ob)) (fmap K π1) (fmap K π2)).
Context (X Y : Gluing F) (E : D)
    (p : Hom E (comma_left_ob Y ^ comma_left_ob X))
    (q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob))).

(** No pullback or inverse input enters the actual object comparison. *)

Definition increasing_image_map
  := GluingExpImageM H K α base X Y E q.

(** The inverse comparison retains only a supplied base inverse. *)

Definition increasing_image_iso
    (comparison : is_iso (exp_cmp H base
      (comma_right_ob X) (comma_right_ob Y)))
  := gluing_exp_image_iso H K α base X Y E q comparison.

Context (original : is_pullback (gluing_exp_result F X Y)
    (gluing_exp_base F source X Y) E p q).
Context (changed : is_pullback
    (gluing_exp_result F' (GluingChangeF H K α X) (GluingChangeF H K α Y))
    (gluing_exp_base F' interpretation
      (GluingChangeF H K α X) (GluingChangeF H K α Y))
    (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
    (gluing_change_exp_right H K α base X Y ∘ fmap K q)).

(** Forward evaluation and transpose laws need no invertibility input. *)

Definition increasing_image_eval
  := gluing_exp_image_eval H K α source interpretation base target
      X Y E p q original changed.

Definition increasing_image_curry {Z : Gluing F}
    (f : @Hom (Gluing F) (@Prod _ (Gluing_HasProduct F source) Z X) Y)
  := gluing_exp_image_curry H K α source interpretation base target
      X Y E p q original changed f.

Context (comparison : is_iso (exp_cmp H base
    (comma_right_ob X) (comma_right_ob Y))).

(** A candidate target pullback suffices for actual image universality. *)

Definition increasing_image_universal
  := gluing_exp_image_universal H K α source interpretation base target
      X Y E p q original changed comparison.

(** Particular image preservation and the cospan inverses supply that
    target candidate through the original transport theorem. *)

Definition increasing_image_preserved
    (image : is_pullback
      (fmap K (gluing_exp_result F X Y))
      (fmap K (gluing_exp_base F source X Y))
      (K E) (fmap K p) (fmap K q))
    (left : is_iso (gluing_change_exp_left K target X Y))
    (right : is_iso (gluing_change_exp_right H K α base X Y))
    (tip : is_iso (gluing_change_exp_tip H K α target X Y))
  := gluing_exp_image_preserved H K α source interpretation base target
      X Y E p q original image left right tip comparison.

End IncreasingImageBounds.

(** ** DecreasingImageBounds

    Fix all four categories at independent object, Hom, equality and law
    levels in this strict order. Chosen structures remain separate inputs. *)

Section DecreasingImageBounds.
Universes o0 h0 e0 l0 o1 h1 e1 l1 o2 h2 e2 l2 o3 h3 e3 l3.
Constraint e3 < h3, h3 < o3, o3 < l3, l3 < h2.
Constraint h2 < e2, e2 < o2, o2 < l2, l2 < e1.
Constraint e1 < h1, h1 < o1, o1 < l1, l1 < h0.
Constraint h0 < e0, e0 < o0, o0 < l0.
Context {C : Cat@{o0 h0 e0 l0 l0}} {D : Cat@{o1 h1 e1 l1 l1}}.
Context {C' : Cat@{o2 h2 e2 l2 l2}} {D' : Cat@{o3 h3 e3 l3 l3}}.
Context {F : Fct C D} {F' : Fct C' D'}.
Context (H : Fct C C') (K : Fct D D').
Context (α : (K ∘F F) ⇒ (F' ∘F H)).
Context {PC : HasProduct C} {EC : HasExponential PC}
    {PD : HasProduct D} {ED : HasExponential PD}
    {PC' : HasProduct C'} {EC' : HasExponential PC'}
    {PD' : HasProduct D'} {ED' : HasExponential PD'}.
Context (source : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (interpretation : ∀ A B : C',
    is_product (F' A) (F' B) (F' ((A × B)%ob)) (fmap F' π1) (fmap F' π2)).
Context (base : ∀ A B : C,
    is_product (H A) (H B) (H ((A × B)%ob)) (fmap H π1) (fmap H π2)).
Context (target : ∀ U V : D,
    is_product (K U) (K V) (K ((U × V)%ob)) (fmap K π1) (fmap K π2)).
Context (X Y : Gluing F) (E : D)
    (p : Hom E (comma_left_ob Y ^ comma_left_ob X))
    (q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob))).

(** No pullback or inverse input enters the actual object comparison. *)

Definition decreasing_image_map
  := GluingExpImageM H K α base X Y E q.

(** The inverse comparison retains only a supplied base inverse. *)

Definition decreasing_image_iso
    (comparison : is_iso (exp_cmp H base
      (comma_right_ob X) (comma_right_ob Y)))
  := gluing_exp_image_iso H K α base X Y E q comparison.

Context (original : is_pullback (gluing_exp_result F X Y)
    (gluing_exp_base F source X Y) E p q).
Context (changed : is_pullback
    (gluing_exp_result F' (GluingChangeF H K α X) (GluingChangeF H K α Y))
    (gluing_exp_base F' interpretation
      (GluingChangeF H K α X) (GluingChangeF H K α Y))
    (K E) (gluing_change_exp_left K target X Y ∘ fmap K p)
    (gluing_change_exp_right H K α base X Y ∘ fmap K q)).

(** Forward evaluation and transpose laws need no invertibility input. *)

Definition decreasing_image_eval
  := gluing_exp_image_eval H K α source interpretation base target
      X Y E p q original changed.

Definition decreasing_image_curry {Z : Gluing F}
    (f : @Hom (Gluing F) (@Prod _ (Gluing_HasProduct F source) Z X) Y)
  := gluing_exp_image_curry H K α source interpretation base target
      X Y E p q original changed f.

Context (comparison : is_iso (exp_cmp H base
    (comma_right_ob X) (comma_right_ob Y))).

(** A candidate target pullback suffices for actual image universality. *)

Definition decreasing_image_universal
  := gluing_exp_image_universal H K α source interpretation base target
      X Y E p q original changed comparison.

(** Particular image preservation and the cospan inverses supply that
    target candidate through the original transport theorem. *)

Definition decreasing_image_preserved
    (image : is_pullback
      (fmap K (gluing_exp_result F X Y))
      (fmap K (gluing_exp_base F source X Y))
      (K E) (fmap K p) (fmap K q))
    (left : is_iso (gluing_change_exp_left K target X Y))
    (right : is_iso (gluing_change_exp_right H K α base X Y))
    (tip : is_iso (gluing_change_exp_tip H K α target X Y))
  := gluing_exp_image_preserved H K α source interpretation base target
      X Y E p q original image left right tip comparison.

End DecreasingImageBounds.

(** ** A Nonidentity Reader Boundary and an Observable Inverse Choice

    Reuse the earlier Boolean Reader interpretation and its particular
    source and transported pullbacks. The base change is identity, but its
    comparison has distinct specified-equal inverse representatives. *)

Section ReaderImage.
Local Existing Instance SetCat_HasExponential.

(** The alternate base inverse changes ignored result tags. Its stored
    respectful action preserves the original observable equality token. *)

Program Definition image_base_inverse_map
  : (TaggedGluingS →S TaggedGluingS) →r (TaggedGluingS →S TaggedGluingS)
  := MakeFunS_resp
    {|resp_func f := gluing_toggle ∘r f
    ; resp_proper f g H x := H x
    |}.

Definition image_base_inverse
  : @is_iso SetCat _ _ (exp_cmp (@IdF SetCat)
      (λ A B, product_universal) TaggedGluingS TaggedGluingS).
Proof.
  exists image_base_inverse_map. split; intros f x.
  - exact (eq_refl, true).
  - exact (eq_refl, false).
Defined.

(** Reuse the original source object and the existing model-change functor. *)

Definition ReaderSourceExp
  := GluingExp ExpChangeReaderF ExpChangeProbe ExpChangeProbe
      ExpChangeSourcePb exp_change_source_q.

Definition ReaderImageMap
  := GluingExpImageM IdF IdF ExpChangeSwapN (λ A B, product_universal)
      ExpChangeProbe ExpChangeProbe ExpChangeSourcePb exp_change_source_q.

Definition reader_image_iso
  := gluing_exp_image_iso IdF IdF ExpChangeSwapN (λ A B, product_universal)
      ExpChangeProbe ExpChangeProbe ExpChangeSourcePb exp_change_source_q
      image_base_inverse.

(** The direct candidate theorem and the image-transport corollary both
    retain the actual mapped evaluation on the actual changed object. *)

Definition reader_image_universal
  := gluing_exp_image_universal IdF IdF ExpChangeSwapN
      exp_change_reader_products exp_change_reader_products
      (λ A B, product_universal) (λ A B, product_universal)
      ExpChangeProbe ExpChangeProbe ExpChangeSourcePb
      exp_change_source_p exp_change_source_q exp_change_image_pullback
      exp_change_transported_pullback image_base_inverse.

Definition reader_image_preserved
  := gluing_exp_image_preserved IdF IdF ExpChangeSwapN
      exp_change_reader_products exp_change_reader_products
      (λ A B, product_universal) (λ A B, product_universal)
      ExpChangeProbe ExpChangeProbe ExpChangeSourcePb
      exp_change_source_p exp_change_source_q exp_change_image_pullback
      exp_change_image_pullback
      (exp_change_identity_comparison TaggedGluingS TaggedGluingS)
      exp_change_right_inverse exp_change_tip_inverse image_base_inverse.

(** This point has an environment-dependent base leg and an observable
    Type-valued commuting witness with a nonconstant Reader action. *)

Definition ReaderImagePoint
  : ExpChangeSourcePb
  := (id_resp; (exp_change_function_family; λ x b, (eq_refl, false))).

Example image_left_identity_computes
  : comma_left ReaderImageMap ReaderImagePoint = ReaderImagePoint.
Proof. reflexivity. Qed.

Example image_right_comparison_computes
  : comma_right ReaderImageMap gluing_toggle (3, false) = (3, true).
Proof. reflexivity. Qed.

Example image_inverse_retains_selected_map
  : comma_right reader_image_iso.1 id_resp (3, false) = (3, true).
Proof. reflexivity. Qed.

Example image_forward_boundary_computes
  : comma_arrow (GluingChangeF IdF IdF ExpChangeSwapN ReaderSourceExp)
      ReaderImagePoint false (3, false) = (3, true).
Proof. reflexivity. Qed.

Example image_inverse_proper_token_computes
  : snd (func_proper (comma_right reader_image_iso.1)
      id_resp id_resp (λ x, (eq_refl, false)) (3, false)) = false.
Proof. reflexivity. Qed.

Example image_inverse_setoid_rewrite
    (f g : TaggedGluingS →S TaggedGluingS) (h : f ≈S g)
  : comma_right reader_image_iso.1 f ≈S comma_right reader_image_iso.1 g.
Proof. rewrite h. reflexivity. Qed.

(** Select an actual transpose of the target's second projection using
    the transported image universal property. The base result observes
    the nonidentity inverse representative; the pullback projection still
    returns the identity left function. *)

Definition reader_image_transpose
  : @Hom (Gluing ExpChangeReaderF)
      (GluingChangeF IdF IdF ExpChangeSwapN ExpChangeProbe)
      (GluingChangeF IdF IdF ExpChangeSwapN ReaderSourceExp)
  := (reader_image_preserved
      (GluingChangeF IdF IdF ExpChangeSwapN ExpChangeProbe)
      (@Cats.Cat.Product.Core.π2 (Gluing ExpChangeReaderF)
        (Gluing_HasProduct ExpChangeReaderF exp_change_reader_products)
        (GluingChangeF IdF IdF ExpChangeSwapN ExpChangeProbe)
        (GluingChangeF IdF IdF ExpChangeSwapN ExpChangeProbe))).1.

Example image_mediator_left_computes
  : exp_change_source_p (comma_left reader_image_transpose (5, true))
      (3, false) = (3, false).
Proof. reflexivity. Qed.

Example image_mediator_right_computes
  : comma_right reader_image_transpose (5, true) (3, false) = (3, true).
Proof. reflexivity. Qed.

End ReaderImage.
