From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.ExponentialPreservation
  Cat.Gluing.ChangeCCC
  Cat.CCC.Functor
  Cat.Pullback.

(** * Independent Universes for Cartesian Closed Gluing Change

    Check the complete package at both strict orders of four category
    bounds, using only supplied comparison pullbacks and inverses.
    No left-category terminal or global pullback choice enters. *)

(** ** IncreasingClosedBounds

    Separate object, Hom, equality and auxiliary law bounds at every endpoint. *)

Section IncreasingClosedBounds.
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
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D,
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y)
        (gluing_exp_base F source X Y) E p q).
Context (image : ∀ X Y : Gluing F,
    is_pullback (fmap K (gluing_exp_result F X Y))
      (fmap K (gluing_exp_base F source X Y))
      (K (pullbacks X Y).1) (fmap K (pullbacks X Y).2.1)
      (fmap K (pullbacks X Y).2.2.1)).
Context (left : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_left K target X Y)).
Context (right : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_right H K α base X Y)).
Context (tip : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_tip H K α target X Y)).
Context (comparison : ∀ X Y : Gluing F,
    is_iso (exp_cmp H base (comma_right_ob X) (comma_right_ob Y))).
Context (EG' : HasExponential (Gluing_HasProduct F' interpretation)).

(** The weak comparison needs neither terminals nor target pullbacks. *)

Definition increasingclosedbounds_weak_comparison
  := gluing_change_exp_cmp_iso H K α source interpretation base target
      pullbacks image left right tip comparison (EG' := EG').

Context (pullbacks' : ∀ X Y : Gluing F',
    ∃ E : D',
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F' ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F' X Y)
        (gluing_exp_base F' interpretation X Y) E p q).
Context {TC : HasTerminal C} {TC' : HasTerminal C'}.
Context (HT : is_terminal (H (@Term C TC)))
    (Hα : is_iso (α (@Term C TC))).

(** Only the two base terminal choices enter the complete package. *)

Definition increasingclosedbounds_closed
  : @IsCCCF (Gluing_CCC F source pullbacks)
      (Gluing_CCC F' interpretation pullbacks') (GluingChangeF H K α)
  := GluingChange_IsCCCF H K α source interpretation base target
      pullbacks image left right tip comparison pullbacks' HT Hα.

Definition increasingclosedbounds_packed
  := GluingChangeCCCF H K α source interpretation base target
      pullbacks image left right tip comparison pullbacks' HT Hα.

(** The generated parent view retains the given functor by conversion. *)

Example increasingclosedbounds_selected_functor
  : @CCCFctToFct _ _ increasingclosedbounds_packed = GluingChangeF H K α
  := eq_refl.

End IncreasingClosedBounds.

(** ** ReversedClosedBounds

    Separate object, Hom, equality and auxiliary law bounds at every endpoint. *)

Section ReversedClosedBounds.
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
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D,
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y)
        (gluing_exp_base F source X Y) E p q).
Context (image : ∀ X Y : Gluing F,
    is_pullback (fmap K (gluing_exp_result F X Y))
      (fmap K (gluing_exp_base F source X Y))
      (K (pullbacks X Y).1) (fmap K (pullbacks X Y).2.1)
      (fmap K (pullbacks X Y).2.2.1)).
Context (left : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_left K target X Y)).
Context (right : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_right H K α base X Y)).
Context (tip : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_tip H K α target X Y)).
Context (comparison : ∀ X Y : Gluing F,
    is_iso (exp_cmp H base (comma_right_ob X) (comma_right_ob Y))).
Context (EG' : HasExponential (Gluing_HasProduct F' interpretation)).

(** The weak comparison needs neither terminals nor target pullbacks. *)

Definition reversedclosedbounds_weak_comparison
  := gluing_change_exp_cmp_iso H K α source interpretation base target
      pullbacks image left right tip comparison (EG' := EG').

Context (pullbacks' : ∀ X Y : Gluing F',
    ∃ E : D',
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F' ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F' X Y)
        (gluing_exp_base F' interpretation X Y) E p q).
Context {TC : HasTerminal C} {TC' : HasTerminal C'}.
Context (HT : is_terminal (H (@Term C TC)))
    (Hα : is_iso (α (@Term C TC))).

(** Only the two base terminal choices enter the complete package. *)

Definition reversedclosedbounds_closed
  : @IsCCCF (Gluing_CCC F source pullbacks)
      (Gluing_CCC F' interpretation pullbacks') (GluingChangeF H K α)
  := GluingChange_IsCCCF H K α source interpretation base target
      pullbacks image left right tip comparison pullbacks' HT Hα.

Definition reversedclosedbounds_packed
  := GluingChangeCCCF H K α source interpretation base target
      pullbacks image left right tip comparison pullbacks' HT Hα.

(** The generated parent view retains the given functor by conversion. *)

Example reversedclosedbounds_selected_functor
  : @CCCFctToFct _ _ reversedclosedbounds_packed = GluingChangeF H K α
  := eq_refl.

End ReversedClosedBounds.
