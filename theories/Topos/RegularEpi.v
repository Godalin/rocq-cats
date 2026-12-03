From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Morphism
  Cat.RegularEpi
  Cat.Pullback
  Topos.Sub
  Topos.Image
  Topos.ImageStability
  Topos.EffectiveEpi.

(** * Regular Epimorphisms in an Elementary Topos

    Reuse effective epimorphisms with the supplied kernel pair. The image
    factor and pullback consumers retain the existing arrows and choices. *)

(** * 初等拓扑斯中的正规满态射

    对给定核对复用有效满态射。像因子与拉回应用保留已有箭头及选择。 *)

Section ToposRegularEpi.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.

(** Every epi is regular using precisely the supplied kernel pair. *)

(** 每个满态射使用恰好给定的核对成为正规满态射。 *)

Definition topos_epi_regular {A B K : C} {e : Hom A B}
    {u v : Hom K A} (H : is_pullback e e K u v) (E : is_epi e)
  : is_regular_epi e
  := (K; (u; (v; epi_kernel_pair_coequalizer H E))).

(** The old image factor is regular, with its ambient selected kernel pair;
    its factor is not replaced or reconstructed. *)

(** 原像因子以环境选定核对成为正规满态射，不替换或重建该因子。 *)

Definition topos_image_factor_regular {A B : C} (f : Hom A B)
  : is_regular_epi (topos_image_factor f)
  := topos_epi_regular (pullback_universal
       (f := topos_image_factor f) (g := topos_image_factor f))
       (topos_image_factor_epi f).

(** A supplied pullback of a regular epi is regular. Its coequalizing pair
    is the independently supplied kernel of the actual pullback leg. *)

(** 正规满态射的给定拉回仍为正规满态射，其余等化对是独立给定的实际拉回腿核对。 *)

Definition topos_pullback_regular_epi {A B Z P K : C}
    {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
    (H : is_pullback e k P u v) (E : is_regular_epi e)
    {r s : Hom K P} (L : is_pullback v v K r s)
  : is_regular_epi v
  := topos_epi_regular L (topos_pullback_epi H (regular_epi_epi E)).

End ToposRegularEpi.
