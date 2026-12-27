From Cats Require Import
  Cat.Regular
  Cat.Product.Core
  Cat.Equalizer
  Cat.Limit.Finite
  Topos.Core
  Topos.Regular
  Topos.RegularFactorization
  Topos.RegularEpiPullback.

(** Relative export repacking preserves every stored component. *)

Example relative_round_trip (R : RegularCat)
  : RegularCatOfIsRegular R (RegularCatToIsRegular R) = R.
Proof. destruct R. reflexivity. Qed.

Example relative_terminal (R : RegularCat)
  : IsRegular_hasTerminal (RegularCatToIsRegular R)
    = RegularCat_hasTerminal R
  := eq_refl.

Example relative_pullback (R : RegularCat)
  : IsRegular_hasPullback (RegularCatToIsRegular R)
    = RegularCat_hasPullback R
  := eq_refl.

Example relative_factorization (R : RegularCat)
  : IsRegular_hasRegularFactorization (RegularCatToIsRegular R)
    = RegularCat_hasRegularFactorization R
  := eq_refl.

Example relative_stability (R : RegularCat)
  : IsRegular_isRegularEpiPullbackStable (RegularCatToIsRegular R)
    = RegularCat_isRegularEpiPullbackStable R
  := eq_refl.

(** Derived limits require an explicit choice. *)

Section RelativeConsumers.
Context {C : Cat} `{RC : !IsRegular C}.

Definition terminal_component
  : HasTerminal C
  := ltac:(typeclasses eauto).

Definition pullback_component
  : HasPullback C
  := ltac:(typeclasses eauto).

Definition factor_component
  : HasRegularFactorization C
  := ltac:(typeclasses eauto).

Definition stability_component
  : IsRegularEpiPullbackStable C
  := ltac:(typeclasses eauto).

Fail Definition product_default
  : HasProduct C
  := ltac:(typeclasses eauto).

Fail Definition equalizer_default
  : HasEqualizer C
  := ltac:(typeclasses eauto).

Definition regular_basis
  : HasFiniteLimitBasis C
  := ltac:(typeclasses eauto).

Example regular_terminal
  : HasFiniteLimitBasis_hasTerminal regular_basis
    = IsRegular_hasTerminal RC
  := eq_refl.

Example regular_pullback
  : HasFiniteLimitBasis_hasPullback regular_basis
    = IsRegular_hasPullback RC
  := eq_refl.

Context {A B X Y : C} (f : Hom A B) (g : Hom X Y)
  (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a).

Example actual_map_rewrite {Q : C} (u v : Hom Q A) (F : u ≈ v)
  : (regular_factor_map f g a b H ∘ regular_factor f) ∘ u
    ≈ (regular_factor g ∘ a) ∘ v.
Proof. rewrite regular_factor_map_source, F. reflexivity. Qed.

End RelativeConsumers.

(** The explicit Topos view preserves the original choices. *)

Section ToposView.
Context (C : Topos).

Fail Definition regular_default
  : IsRegular C
  := ltac:(typeclasses eauto).

Let R := ToposToRegularCat C.

Example original_category
  : (R : Cat) = (C : Cat)
  := eq_refl.

Example original_terminal
  : RegularCat_hasTerminal R
    = CartCat_hasTerminal (CCCToCartCat (ToposToCCC C))
  := eq_refl.

Example original_pullback
  : RegularCat_hasPullback R = Topos_hasPullback C
  := eq_refl.

Example original_factorization
  : RegularCat_hasRegularFactorization R
    = @ToposRegularFactorization C _ _ _ _ _
  := eq_refl.

Example original_stability
  : RegularCat_isRegularEpiPullbackStable R
    = @ToposRegularEpiPullbackStable C _ _ _ _ _
  := eq_refl.

End ToposView.

(** Extending independent hierarchies shares the chosen limits. *)

Minks.Struct CartRegular
  extends CartCat, RegularCat.

Example shared_terminal (C : CartRegular)
  : CartCat_hasTerminal (CartRegularToCartCat C)
    = RegularCat_hasTerminal (CartRegularToRegularCat C)
  := eq_refl.

Minks.Struct RegularTopos
  extends RegularCat, Topos.

Example shared_basis (C : RegularTopos)
  : RegularCatToFiniteLimitCat (RegularToposToRegularCat C)
    = ToposToFiniteLimitCat (RegularToposToTopos C)
  := eq_refl.

(** Competing binary products must not change the pullback basis. *)

Section BasisSelection.
Context {C : Cat} `{HT : !HasTerminal C} `{PB : !HasPullback C}.
Context `{HP : !HasProduct C} `{HE : !HasEqualizer C}.

Let B : HasFiniteLimitBasis C := ltac:(typeclasses eauto).

Let choices := fst (finite_limit_bases C) B.

Example retained_terminal
  : HasCart_hasTerminal (fst choices) = HT
  := eq_refl.

Example derived_products
  : HasCart_hasProduct (fst choices) = @PullbackProduct C HT PB
  := eq_refl.

Example derived_equalizers
  : snd choices = @PullbackEqualizer C HT PB
  := eq_refl.

Example derived_pullbacks
  : HasFiniteLimitBasis_hasPullback
      (snd (finite_limit_bases C) (MakeHasCart C HT HP, HE))
    = @ProductEqualizerPullback C HP HE
  := eq_refl.

End BasisSelection.
