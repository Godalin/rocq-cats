From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Image
  Cat.RegularEpi
  Cat.RegularImage
  Cat.RegularImageMap.

(** * Chosen Regular Factorizations on a Fixed Category

    One Type-valued choice retains the object, both factors, their equation
    and the regularity of that same source factor. The choice depends only
    on [C] and requires no additional coherence or respectfulness laws. *)

(** * 固定范畴上的选定正规分解

    一个 Type 值选择保留对象、两个因子、分解方程及同一源因子的正规性。
    选择只依赖于范畴 [C]，无需额外的相干律或保相等律。 *)

Minks.Mixin HasRegularFactorization (C : Cat)
  :=
  { regular_factorization {A B : C} (f : Hom A B)
      : ∃ I : C, ∃ e : Hom A I, ∃ m : I ↣ B,
          (m ∘ e ≈ f) ∧ is_regular_epi e
  }.

(** ** Views of the Stored Choice

    Project every piece once, retaining conversion to the original choice.
    These views do not select another image or coequalizer. *)

(** ** 所存选择的视图

    每项数据只投影一次，保留到原选择的转化；这些视图不选择另一个像或余等化子。 *)

Section RegularFactorizationViews.
Context {C : Cat} `{RF : !HasRegularFactorization C}.

(** The stored middle object. *)

(** 所存中间对象。 *)

Definition RegularFactorObj {A B : C} (f : Hom A B) : C
  := (regular_factorization f).1.

(** The stored source factor. *)

(** 所存源因子。 *)

Definition regular_factor {A B : C} (f : Hom A B) : Hom A (RegularFactorObj f)
  := (regular_factorization f).2.1.

(** The stored monic inclusion. *)

(** 所存单态包含。 *)

Definition regular_mono {A B : C} (f : Hom A B) : RegularFactorObj f ↣ B
  := (regular_factorization f).2.2.1.

(** The stored factorization equation. *)

(** 所存分解方程。 *)

Definition regular_factor_comm {A B : C} (f : Hom A B)
  : regular_mono f ∘ regular_factor f ≈ f
  := fst (regular_factorization f).2.2.2.

(** The regularity witness of precisely the stored factor. *)

(** 恰好所存因子的正规性见证。 *)

Definition regular_factor_regular {A B : C} (f : Hom A B)
  : is_regular_epi (regular_factor f)
  := snd (regular_factorization f).2.2.2.

(** The general candidate image retains this same factor. *)

(** 一般候选像保留同一因子。 *)

Definition regular_factor_is_image {A B : C} (f : Hom A B)
  : is_image f (regular_mono f)
  := regular_factor_image f (regular_factor f) (regular_factor_regular f)
       (regular_mono f) (regular_factor_comm f).

(** The general square construction acts on the stored choices. *)

(** 一般方形构造作用于所存选择。 *)

Definition regular_factor_map {A B X Y : C} (f : Hom A B) (g : Hom X Y)
    (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a)
  : Hom (RegularFactorObj f) (RegularFactorObj g)
  := regular_image_map (regular_factor f) (regular_factor_regular f)
       (regular_mono f) (regular_factor g) (regular_mono g) a b
       (regular_image_factored_square f g _ _ (regular_factor_comm f)
         _ _ (regular_factor_comm g) a b H).

(** Preserve the stored source boundary. *)

(** 保持所存源边界。 *)

Theorem regular_factor_map_source {A B X Y : C} (f : Hom A B) (g : Hom X Y)
    (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a)
  : regular_factor_map f g a b H ∘ regular_factor f ≈ regular_factor g ∘ a.
Proof. apply regular_image_map_source. Qed.

(** Preserve the stored inclusion boundary. *)

(** 保持所存包含边界。 *)

Theorem regular_factor_map_target {A B X Y : C} (f : Hom A B) (g : Hom X Y)
    (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a)
  : regular_mono g ∘ regular_factor_map f g a b H ≈ b ∘ regular_mono f.
Proof. apply regular_image_map_target. Qed.

End RegularFactorizationViews.

(** Two independent choices compare by the accepted regular-image diagonal.
    No equality of middle objects, choices or witnesses is required. *)

(** 两个独立选择通过已接收的正规像对角比较，不要求中间对象、选择或见证相等。 *)

Definition regular_factor_compare {C : Cat} (RF RG : HasRegularFactorization C)
    {A B : C} (f : Hom A B)
  : Hom (@RegularFactorObj C RF A B f) (@RegularFactorObj C RG A B f).
Proof.
  apply (regular_image_compare (@regular_factor C RF A B f)
    (@regular_factor_regular C RF A B f) (@regular_mono C RF A B f)
    (@regular_factor C RG A B f) (@regular_mono C RG A B f)).
  rewrite !regular_factor_comm. reflexivity.
Defined.

(** Its inverse is the corresponding stored reverse comparison. *)

(** 其逆是对应的所存反向比较。 *)

Definition regular_factor_compare_iso {C : Cat} (RF RG : HasRegularFactorization C)
    {A B : C} (f : Hom A B) : is_iso (regular_factor_compare RF RG f).
Proof.
  unfold regular_factor_compare.
  apply regular_image_compare_iso. exact (regular_factor_regular f).
Defined.

(** The comparison preserves both independently stored source factors. *)

(** 比较保持两个独立存储的源因子。 *)

Theorem regular_factor_compare_source {C : Cat} (RF RG : HasRegularFactorization C)
    {A B : C} (f : Hom A B)
  : regular_factor_compare RF RG f ∘ @regular_factor C RF A B f
      ≈ @regular_factor C RG A B f.
Proof. unfold regular_factor_compare. apply regular_image_compare_source. Qed.

(** The comparison preserves both independently stored inclusions. *)

(** 比较保持两个独立存储的包含。 *)

Theorem regular_factor_compare_target {C : Cat} (RF RG : HasRegularFactorization C)
    {A B : C} (f : Hom A B)
  : @regular_mono C RG A B f ∘ regular_factor_compare RF RG f
      ≈ @regular_mono C RF A B f.
Proof. unfold regular_factor_compare. apply regular_image_compare_target. Qed.
