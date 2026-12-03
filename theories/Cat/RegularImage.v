From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Image
  Cat.RegularEpi.

(** * Images of Regular Epimorphic-Monic Factorizations

    Work with given factors, their specified equation and Type-valued
    regularity data. No limits, classifier or chosen images are assumed. *)

(** * 正规满单分解的像

    使用给定因子、指定分解方程与 Type 值正规性数据，不假定极限、分类子或选定像。 *)

(** The original regular factor and its diagonals supply the existing image
    candidate, without reconstructing a coequalizer universal property. *)

(** 原正规因子及其对角给出现有像候选，不重建余等化子泛性质。 *)

Definition regular_factor_image {C : Cat} {A B I : C}
    (f : Hom A B) (e : Hom A I) (E : is_regular_epi e)
    (m : I ↣ B) (H : m ∘ e ≈ f) : is_image f m.
Proof.
  split.
  - exists e. symmetry. exact H.
  - intros s [a F].
    assert (K : s ∘ a ≈ m ∘ e).
    { transitivity f; [symmetry; exact F | symmetry; exact H]. }
    exists (regular_epi_diagonal e E (sub_mono _ s) a m K).
    symmetry. exact (regular_epi_diagonal_bottom e E (sub_mono _ s) a m K).
Defined.

(** ** Comparing Two Given Factorizations

    Both directions use the corresponding stored regular-epi diagonal.
    All boundaries and inverse laws use specified Hom equality. *)

(** ** 比较两个给定分解

    两个方向各使用相应的所存正规满态对角，所有边界与互逆律均使用指定 Hom 相等。 *)

Section RegularImageComparison.
Context {C : Cat} {A B I J : C}
  (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
  (d : Hom A J) (D : is_regular_epi d) (n : J ↣ B)
  (H : n ∘ d ≈ m ∘ e).

(** Keep the forward diagonal itself as the comparison map. *)

(** 保留正向对角本身作为比较映射。 *)

Definition regular_image_compare : Hom I J
  := regular_epi_diagonal e E n d m H.

(** The comparison preserves the original source factor. *)

(** 比较保持原来的源因子。 *)

Theorem regular_image_compare_source : regular_image_compare ∘ e ≈ d.
Proof. apply regular_epi_diagonal_top. Qed.

(** The comparison preserves the inclusion into the original target. *)

(** 比较保持到原目标的包含。 *)

Theorem regular_image_compare_target : n ∘ regular_image_compare ≈ m.
Proof. apply regular_epi_diagonal_bottom. Qed.

(** Retain the reverse diagonal as the specified inverse. *)

(** 保留反向对角作为指定逆。 *)

Definition regular_image_compare_iso : is_iso regular_image_compare.
Proof.
  exists (regular_epi_diagonal d D m e n (symmetry H)). split.
  - apply (@mor_mono C I B m I).
    rewrite <- comp_assoc, regular_epi_diagonal_bottom.
    rewrite regular_image_compare_target, comp_id_r. reflexivity.
  - apply (@mor_mono C J B n J).
    rewrite <- comp_assoc, regular_image_compare_target.
    rewrite regular_epi_diagonal_bottom, comp_id_r. reflexivity.
Defined.

(** Any arrow with the source boundary is this comparison. *)

(** 任何满足源边界的箭头都与此比较相等。 *)

Theorem regular_image_compare_unique (k : Hom I J) (K : k ∘ e ≈ d)
  : k ≈ regular_image_compare.
Proof. apply (regular_epi_epi E). rewrite K, regular_image_compare_source. reflexivity. Qed.

End RegularImageComparison.
