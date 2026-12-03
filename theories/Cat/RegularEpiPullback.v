From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Pullback
  Cat.Image
  Cat.RegularEpi
  Cat.RegularImage.

(** * Regular Epimorphisms Stable under Given Pullbacks

    The native category is the only key. Given a pullback and regularity
    of its original arrow, retain regularity data for the actual leg [v].
    No chosen pullbacks, terminal object or factorizations are required. *)

(** * 关于给定拉回稳定的正规满态射

    原生范畴是唯一键。给定拉回及原箭头的正规性，保留实际腿 [v] 的正规性数据。
    不要求选定拉回、终对象或分解。 *)

Minks.Mixin IsRegularEpiPullbackStable (C : Cat)
  :=
  { regular_epi_pullback_stable {A B Z P : C}
      {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
      (H : is_pullback e k P u v) (E : is_regular_epi e)
      : is_regular_epi v
  }.

(** ** Images and Comparisons of the Actual Leg

    Extend the given pullback leg by any supplied mono. The existing
    regular-image theory supplies its candidate image and comparisons;
    no pullback existence or new image choice is used. *)

(** ** 实际腿的像与比较

    以任意给定单态射延伸给定拉回腿，已有正规像理论给出候选像与比较；
    不使用拉回存在性或新的像选择。 *)

Section RegularPullbackImages.
Context {C : Cat} `{RS : !IsRegularEpiPullbackStable C}
  {A B Z P : C} {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
  (H : is_pullback e k P u v) (E : is_regular_epi e).
Context {Y : C} (m : Z ↣ Y) (f : Hom P Y) (F : m ∘ v ≈ f).

(** The image candidate retains the original leg [v] as factor. *)

(** 候选像保留原腿 [v] 为因子。 *)

Definition regular_pullback_image : is_image f m
  := regular_factor_image f v (regular_epi_pullback_stable H E) m F.

(** Against another given regular factorization, the original diagonal
    is the comparison; its square is derived from the two equations. *)

(** 关于另一个给定正规分解，原对角就是比较；其方形由两条分解方程导出。 *)

Definition regular_pullback_compare {J : C} (d : Hom P J) (n : J ↣ Y)
    (G : n ∘ d ≈ f) : Hom Z J.
Proof.
  apply (regular_image_compare v (regular_epi_pullback_stable H E) m d n).
  rewrite G, F. reflexivity.
Defined.

(** The corresponding reverse regular-image diagonal is the stored inverse. *)

(** 对应的反向正规像对角是所存逆。 *)

Definition regular_pullback_compare_iso {J : C} (d : Hom P J)
    (D : is_regular_epi d) (n : J ↣ Y) (G : n ∘ d ≈ f)
  : is_iso (regular_pullback_compare d n G).
Proof. unfold regular_pullback_compare. apply regular_image_compare_iso. exact D. Defined.

End RegularPullbackImages.
