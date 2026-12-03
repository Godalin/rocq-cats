From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.RegularEpi
  Cat.RegularImageMap
  Topos.Sub
  Topos.Image
  Topos.RegularEpi.

(** * Maps between the Original Topos Images

    A given two-sided square acts on the old image factors and inclusions.
    No new image, arrow category or default functor is chosen. *)

(** * 原拓扑斯像之间的映射

    给定双边方形作用于旧像因子及包含，不选择新的像、箭头范畴或默认函子。 *)

Section ToposImageMap.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B X Y : C} (f : Hom A B) (g : Hom X Y)
  (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a).

(** Rewrite only the two existing factorization equations. *)

(** 仅改写两个现有分解方程。 *)

Lemma topos_image_map_square
  : b ∘ (ToposImage f ∘ topos_image_factor f)
      ≈ (ToposImage g ∘ topos_image_factor g) ∘ a.
Proof.
  exact (regular_image_factored_square f g _ _ (topos_image_factor_comm f)
    _ _ (topos_image_factor_comm g) a b H).
Qed.

(** Retain the source image factor's original regular-epi diagonal. *)

(** 保留源像因子的原正规满态对角。 *)

Definition topos_image_map : Hom (ToposImage f) (ToposImage g)
  := regular_image_map (topos_image_factor f) (topos_image_factor_regular f)
       (sub_mono _ (ToposImage f)) (topos_image_factor g)
       (sub_mono _ (ToposImage g)) a b topos_image_map_square.

(** The source equation keeps the old factors over [a]. *)

(** 源方程在 [a] 上保留旧因子。 *)

Theorem topos_image_map_source
  : topos_image_map ∘ topos_image_factor f ≈ topos_image_factor g ∘ a.
Proof. apply regular_image_map_source. Qed.

(** The target equation keeps the old inclusions over [b]. *)

(** 目标方程在 [b] 上保留旧包含。 *)

Theorem topos_image_map_target : ToposImage g ∘ topos_image_map ≈ b ∘ ToposImage f.
Proof. apply regular_image_map_target. Qed.

(** With an explicit reverse square and both source inverse laws, retain
    the reverse image map as the specified inverse. *)

(** 给定显式反向方形及两条源互逆律时，保留反向像映射作为指定逆。 *)

Definition topos_image_map_iso (a' : Hom X A) (b' : Hom Y B)
    (G : b' ∘ g ≈ f ∘ a')
    (L : a' ∘ a ≈ id[A]) (R : a ∘ a' ≈ id[X]) : is_iso topos_image_map.
Proof.
  assert (K : b' ∘ (ToposImage g ∘ topos_image_factor g)
      ≈ (ToposImage f ∘ topos_image_factor f) ∘ a').
  { rewrite !topos_image_factor_comm. exact G. }
  exact (regular_image_map_iso (topos_image_factor f) (topos_image_factor_regular f)
    (sub_mono _ (ToposImage f)) (topos_image_factor g)
    (topos_image_factor_regular g) (sub_mono _ (ToposImage g))
    a b topos_image_map_square a' b' K L R).
Defined.

End ToposImageMap.
