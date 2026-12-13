From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.RegularEpi
  Cat.RegularImage.

(** * Maps between Given Regular Images

    The factored square is the boundary of the original regular-epi diagonal.
    Target regularity is unnecessary until constructing a reverse map. *)

(** * 给定正规像之间的映射

    分解后的方形是原正规满态对角的边界；只有构造反向映射时才需要目标正规性。 *)

(** Given factorization equations transport a square of the original arrows
    to the factored boundary; no regularity or choice is needed here. *)

(** 给定分解方程将原箭头的方形运输到分解边界，此处不需正规性或选择。 *)

Lemma regular_image_factored_square {C : Cat} {A B I X Y J : C}
    (f : Hom A B) (g : Hom X Y) (e : Hom A I) (m : I ↣ B)
    (F : m ∘ e ≈ f) (d : Hom X J) (n : J ↣ Y) (G : n ∘ d ≈ g)
    (a : Hom A X) (b : Hom B Y) (H : b ∘ f ≈ g ∘ a)
  : b ∘ (m ∘ e) ≈ (n ∘ d) ∘ a.
Proof. rewrite F, G. exact H. Qed.

(** Fix a commuting square between two factorizations. The regular
    epimorphism [e] and the monomorphism [n] determine a unique map
    between the intermediate objects [I] and [J]. *)

(** 固定两个分解之间的交换方形。正规满态射 [e] 和单态射 [n] 唯一确定
    中间对象 [I] 到 [J] 的映射。 *)

Section RegularImageMap.
Context {C : Cat} {A B I A' B' J : C}
  (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
  (d : Hom A' J) (n : J ↣ B') (a : Hom A A') (b : Hom B B')
  (H : b ∘ (m ∘ e) ≈ (n ∘ d) ∘ a).

(** Reassociate the square without identifying its native law witnesses. *)

(** 重结合方形，不识别其原生律见证。 *)

Lemma regular_image_map_square : n ∘ (d ∘ a) ≈ (b ∘ m) ∘ e.
Proof. rewrite <- comp_assoc, <- H, comp_assoc. reflexivity. Qed.

(** Keep the source regular-epi mediator against the target mono. *)

(** 保留源正规满态射关于目标单态射的中介。 *)

Definition regular_image_map : Hom I J
  := regular_epi_diagonal e E n (d ∘ a) (b ∘ m) regular_image_map_square.

(** The map preserves the given source factor over [a]. *)

(** 映射在 [a] 上保持给定源因子。 *)

Theorem regular_image_map_source : regular_image_map ∘ e ≈ d ∘ a.
Proof. apply regular_epi_diagonal_top. Qed.

(** The map preserves the given target inclusion over [b]. *)

(** 映射在 [b] 上保持给定目标包含。 *)

Theorem regular_image_map_target : n ∘ regular_image_map ≈ b ∘ m.
Proof. apply regular_epi_diagonal_bottom. Qed.

(** The source boundary uniquely determines the induced map. *)

(** 源边界唯一确定诱导映射。 *)

Theorem regular_image_map_unique (k : Hom I J) (K : k ∘ e ≈ d ∘ a)
  : k ≈ regular_image_map.
Proof. apply (regular_epi_epi E). rewrite K, regular_image_map_source. reflexivity. Qed.

End RegularImageMap.

(** ** Congruence, Units and Composition

    Cancellation compares arbitrary square witnesses. Congruence only needs
    the source map equality: the two valid target boundaries already suffice. *)

(** ** 保相等、单位与复合

    消去比较任意方形见证。保相等只需源映射相等，因为两条有效目标边界已经足够。 *)

Section RegularImageMapLaws.
Context {C : Cat} {A B I A' B' J : C}
  (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
  (d : Hom A' J) (n : J ↣ B') (a : Hom A A') (b : Hom B B')
  (H : b ∘ (m ∘ e) ≈ (n ∘ d) ∘ a).

(** Independent regularity and square witnesses respect source Hom equality;
    no equality of witnesses or additional target-equality field is required. *)

(** 独立正规性及方形见证保持源 Hom 相等，不要求见证相等或附加目标相等字段。 *)

Theorem regular_image_map_congr (E' : is_regular_epi e)
    (a' : Hom A A') (b' : Hom B B')
    (H' : b' ∘ (m ∘ e) ≈ (n ∘ d) ∘ a') (F : a ≈ a')
  : regular_image_map e E m d n a b H ≈ regular_image_map e E' m d n a' b' H'.
Proof. apply (regular_epi_epi E). rewrite !regular_image_map_source, F. reflexivity. Qed.

(** Composition is determined by the composite source boundary. *)

(** 复合由复合的源边界确定。 *)

Theorem regular_image_map_comp {A'' B'' K : C}
    (q : Hom A'' K) (p : K ↣ B'') (D : is_regular_epi d)
    (c : Hom A' A'') (v : Hom B' B'')
    (G : v ∘ (n ∘ d) ≈ (p ∘ q) ∘ c)
    (L : (v ∘ b) ∘ (m ∘ e) ≈ (p ∘ q) ∘ (c ∘ a))
  : regular_image_map e E m q p (c ∘ a) (v ∘ b) L
      ≈ regular_image_map d D n q p c v G ∘ regular_image_map e E m d n a b H.
Proof.
  apply (regular_epi_epi E).
  rewrite regular_image_map_source.
  symmetry. rewrite comp_assoc, regular_image_map_source.
  rewrite <- comp_assoc, regular_image_map_source, comp_assoc. reflexivity.
Qed.

End RegularImageMapLaws.

(** A unit square gives the identity without equating its square witness. *)

(** 单位方形给出恒等映射，不识别其方形见证。 *)

Theorem regular_image_map_id {C : Cat} {A B I : C}
    (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
    (H : id[B] ∘ (m ∘ e) ≈ (m ∘ e) ∘ id[A])
  : regular_image_map e E m e m id[A] id[B] H ≈ id[I].
Proof. apply (regular_epi_epi E). rewrite regular_image_map_source, comp_id_l, comp_id_r. reflexivity. Qed.

(** ** Changing the Given Factorizations

    Compare each presentation by the accepted original diagonals. The square
    between induced maps commutes by their source boundaries alone. *)

(** ** 更换给定分解

    使用已接收的原对角比较各个展示，仅由源边界证明诱导映射间的方形交换。 *)

Theorem regular_image_map_compare {C : Cat} {A B I I' X Y J J' : C}
    (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
    (e' : Hom A I') (E' : is_regular_epi e') (m' : I' ↣ B)
    (F : m' ∘ e' ≈ m ∘ e)
    (d : Hom X J) (D : is_regular_epi d) (n : J ↣ Y)
    (d' : Hom X J') (n' : J' ↣ Y) (G : n' ∘ d' ≈ n ∘ d)
    (a : Hom A X) (b : Hom B Y)
    (H : b ∘ (m ∘ e) ≈ (n ∘ d) ∘ a)
    (H' : b ∘ (m' ∘ e') ≈ (n' ∘ d') ∘ a)
  : regular_image_compare d D n d' n' G ∘ regular_image_map e E m d n a b H
      ≈ regular_image_map e' E' m' d' n' a b H' ∘ regular_image_compare e E m e' m' F.
Proof.
  apply (regular_epi_epi E).
  rewrite !comp_assoc, regular_image_map_source, regular_image_compare_source.
  rewrite <- comp_assoc, regular_image_compare_source, regular_image_map_source. reflexivity.
Qed.

(** ** Explicit Reverse Squares

    A reverse square and the two source inverse laws give a stored inverse.
    No invertibility is inferred from a forward square alone. *)

(** ** 显式反向方形

    反向方形及两条源互逆律给出所存逆，不从单独的正向方形推断可逆性。 *)

Definition regular_image_map_iso {C : Cat} {A B I A' B' J : C}
    (e : Hom A I) (E : is_regular_epi e) (m : I ↣ B)
    (d : Hom A' J) (D : is_regular_epi d) (n : J ↣ B')
    (a : Hom A A') (b : Hom B B')
    (H : b ∘ (m ∘ e) ≈ (n ∘ d) ∘ a)
    (a' : Hom A' A) (b' : Hom B' B)
    (G : b' ∘ (n ∘ d) ≈ (m ∘ e) ∘ a')
    (L : a' ∘ a ≈ id[A]) (R : a ∘ a' ≈ id[A'])
  : is_iso (regular_image_map e E m d n a b H).
Proof.
  exists (regular_image_map d D n e m a' b' G). split.
  - apply (regular_epi_epi E).
    unfold is_linv_of.
    rewrite comp_assoc, regular_image_map_source, <- comp_assoc.
    rewrite regular_image_map_source, comp_assoc, L, comp_id_r, comp_id_l. reflexivity.
  - apply (regular_epi_epi D).
    unfold is_rinv_of.
    rewrite comp_assoc, regular_image_map_source, <- comp_assoc.
    rewrite regular_image_map_source, comp_assoc, R, comp_id_r, comp_id_l. reflexivity.
Defined.
