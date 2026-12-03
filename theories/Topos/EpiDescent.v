From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Morphism
  Cat.Subobject
  Topos.Sub
  Topos.Conjunction.

(** * Epimorphic Descent through Monomorphisms

    A classifier detects when a bottom arrow factors through a monomorphism.
    Epimorphic cancellation descends that truth from the top edge. No chosen
    pullbacks, exponentials or quotient structures are needed. *)

(** * 经单态射的满态下降

    分类子检测底边是否经单态射分解；满态消去将此真值从上边下降。
    无需选定拉回、指数或商结构。 *)

Section EpiDescent.
Context {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT}.
Context {A B X Y : C} (e : Hom A B) (E : is_epi e)
    (m : X ↣ Y) (a : Hom A X) (b : Hom B Y)
    (H : m ∘ a ≈ b ∘ e).

(** The bottom edge retains an actual classifier factor. *)

(** 底边保留实际的分类子分解因子。 *)

Definition epi_descent_factor : is_factored_through m b.
Proof.
  apply (fst (classifier_char_factor m b)).
  apply E. rewrite comp_assoc, <- H.
  pose (T := snd (classifier_char_factor m (m ∘ a))).
  assert (K : χ m ∘ (m ∘ a) ≈ truth ∘ !).
  { apply T. exists a. reflexivity. }
  rewrite K, comp_assoc, term_comp_l. reflexivity.
Defined.

(** Read the diagonal from that same retained factor. *)

(** 从同一保留因子读取对角箭头。 *)

Definition epi_descent : Hom B X := epi_descent_factor.1.

(** The classifier factor supplies the bottom triangle. *)

(** 分类子因子给出下三角形。 *)

Theorem epi_descent_bottom : m ∘ epi_descent ≈ b.
Proof. symmetry. exact epi_descent_factor.2. Qed.

(** Monicity recovers the top triangle from the given square. *)

(** 单态性从给定方形恢复上三角形。 *)

Theorem epi_descent_top : epi_descent ∘ e ≈ a.
Proof.
  apply (@mor_mono C X Y m A). rewrite <- comp_assoc, epi_descent_bottom.
  symmetry. exact H.
Qed.

(** Any other diagonal with the bottom triangle is the same in Hom equality. *)

(** 任何满足下三角形的其他对角箭头都在 Hom 相等下相同。 *)

Theorem epi_descent_unique (d : Hom B X) (Hd : m ∘ d ≈ b)
  : d ≈ epi_descent.
Proof. apply (@mor_mono C X Y m B). rewrite Hd, epi_descent_bottom. reflexivity. Qed.

End EpiDescent.

(** ** Invertible Epimorphic Monomorphisms

    Apply the diagonal construction to the identity square. The inverse is
    the retained classifier factor, not an additional choice. *)

(** ** 可逆的满单态射

    对恒等方形应用对角构造；逆就是保留的分类子因子，而非额外选择。 *)

Section Balanced.
Context {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT}.

(** A monomorphism that is epimorphic has a specified inverse. *)

(** 同时为满态射的单态射具有指定的逆。 *)

Definition topos_mono_epi_iso {X Y : C} (m : X ↣ Y) (E : is_epi m)
  : is_iso m.
Proof.
  assert (H : m ∘ id[X] ≈ id[Y] ∘ m).
  { rewrite comp_id_l, comp_id_r. reflexivity. }
  exists (epi_descent m E m id[X] id[Y] H). split.
  - exact (epi_descent_top m E m id[X] id[Y] H).
  - exact (epi_descent_bottom m E m id[X] id[Y] H).
Defined.

End Balanced.

(** ** Comparison of Epimorphic-Monic Factorizations

    Fix two factorizations of the same arrow. Descent supplies the two
    comparison maps; monicity proves their inverse laws without identifying
    either middle object or any law witness. *)

(** ** 满单分解的比较

    固定同一箭头的两个分解。下降给出双向比较映射；单态性证明互逆律，
    不识别中间对象或任何律见证。 *)

Section FactorizationComparison.
Context {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT}.
Context {A B I J : C} (e : Hom A I) (E : is_epi e)
    (m : I ↣ B) (d : Hom A J) (D : is_epi d) (n : J ↣ B)
    (H : n ∘ d ≈ m ∘ e).

(** The forward comparison is the same classifier-selected diagonal. *)

(** 正向比较就是同一分类子选定对角箭头。 *)

Definition epi_mono_compare : Hom I J := epi_descent e E n d m H.

(** The comparison preserves the factor from the source. *)

(** 比较保持来自源的分解因子。 *)

Theorem epi_mono_compare_source : epi_mono_compare ∘ e ≈ d.
Proof. exact (epi_descent_top e E n d m H). Qed.

(** The comparison preserves the inclusion into the target. *)

(** 比较保持到目标的包含。 *)

Theorem epi_mono_compare_target : n ∘ epi_mono_compare ≈ m.
Proof. exact (epi_descent_bottom e E n d m H). Qed.

(** Retain the reverse descent as the inverse, with specified Hom laws. *)

(** 保留反向下降作为逆，并给出指定 Hom 互逆律。 *)

Definition epi_mono_compare_iso : is_iso epi_mono_compare.
Proof.
  pose (K := symmetry H).
  pose (r := epi_descent d D m e n K).
  exists r. unfold r. split.
  - apply (@mor_mono C I B m I).
    rewrite <- comp_assoc, (epi_descent_bottom d D m e n K).
    rewrite epi_mono_compare_target, comp_id_r. reflexivity.
  - apply (@mor_mono C J B n J).
    rewrite <- comp_assoc, epi_mono_compare_target.
    rewrite (epi_descent_bottom d D m e n K), comp_id_r. reflexivity.
Defined.

End FactorizationComparison.
