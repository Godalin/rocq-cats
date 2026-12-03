From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.RegularEpi
  Cat.RegularImage
  Topos.Sub
  Topos.Image
  Topos.RegularEpi.

(** * Comparing Regular Factorizations with the Original Topos Image

    Keep all named choices, the old image factor and its inclusion. An
    arbitrary supplied regular/mono factorization compares by the general
    diagonal construction, without selecting another image. *)

(** * 比较正规分解与原拓扑斯像

    保留所有具名选择、原像因子及包含。任意给定正规满单分解经一般对角构造
    与其比较，不选择另一个像。 *)

Section ToposRegularImage.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B I : C} (f : Hom A B) (e : Hom A I)
  (E : is_regular_epi e) (m : I ↣ B) (H : m ∘ e ≈ f).

(** The original image factor supplies the commuting comparison square. *)

(** 原像因子给出交换的比较方形。 *)

Lemma topos_regular_image_square
  : ToposImage f ∘ topos_image_factor f ≈ m ∘ e.
Proof. rewrite topos_image_factor_comm, H. reflexivity. Qed.

(** The comparison is the original regular-epi diagonal into the old image. *)

(** 比较是进入旧像的原正规满态对角。 *)

Definition topos_regular_image_compare : Hom I (ToposImage f)
  := regular_image_compare e E m (topos_image_factor f)
       (sub_mono _ (ToposImage f))
       topos_regular_image_square.

(** The source factor is preserved in specified Hom equality. *)

(** 源因子在指定 Hom 相等下保持。 *)

Theorem topos_regular_image_compare_source
  : topos_regular_image_compare ∘ e ≈ topos_image_factor f.
Proof. apply regular_image_compare_source. Qed.

(** The inclusion is preserved in specified Hom equality. *)

(** 包含在指定 Hom 相等下保持。 *)

Theorem topos_regular_image_compare_target
  : ToposImage f ∘ topos_regular_image_compare ≈ m.
Proof. apply regular_image_compare_target. Qed.

(** Its stored inverse is the corresponding reverse regular-epi diagonal. *)

(** 其所存逆就是对应的反向正规满态对角。 *)

Definition topos_regular_image_compare_iso : is_iso topos_regular_image_compare
  := regular_image_compare_iso e E m (topos_image_factor f)
       (topos_image_factor_regular f) (sub_mono _ (ToposImage f))
       topos_regular_image_square.

End ToposRegularImage.
