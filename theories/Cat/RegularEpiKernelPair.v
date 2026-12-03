From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Pullback
  Cat.Coequalizer
  Cat.RegularEpi.

(** * Regular Epimorphisms Coequalize Given Kernel Pairs

    Retain the original parallel pair and coequalizer mediator stored by
    regularity. The supplied kernel pair only transports the input equation;
    no chosen pullbacks, classifier or new coequalizer are required. *)

(** * 正规满态射余等化给定核对

    保留正规性所存原平行对及余等化中介。给定核对仅运输输入方程，
    不要求选定拉回、分类子或新的余等化子。 *)

(** Transport the coequalizing witness along the supplied kernel mediator.
    This is transparent because a stored coequalizer operation may compute
    from that Type-valued witness; the computation regression checks this. *)

(** 沿给定核中介运输余等化见证。此构造保持透明，因为所存余等化运算可依赖
    该 Type 值见证计算；计算回归检查此依赖。 *)

Definition kernel_pair_coequalizing {C : Cat} {A B K Z : C}
    {e : Hom A B} {u v : Hom K A} (H : is_pullback e e K u v)
    (h : Hom A Z) (L : h ∘ u ≈ h ∘ v)
    {X : C} (r s : Hom X A) (F : e ∘ r ≈ e ∘ s)
  : h ∘ r ≈ h ∘ s.
Proof.
  destruct (snd H X r s F) as [q Q].
  destruct (this Q) as [Q1 Q2].
  transitivity (h ∘ (u ∘ q)).
  - exact (comp_proper h h (reflexivity h) r (u ∘ q) (symmetry Q1)).
  - transitivity ((h ∘ u) ∘ q).
    + symmetry. exact (comp_assoc h u q).
    + transitivity ((h ∘ v) ∘ q).
      * exact (comp_proper (h ∘ u) (h ∘ v) L q q (reflexivity q)).
      * transitivity (h ∘ (v ∘ q)).
        -- exact (comp_assoc h v q).
        -- exact (comp_proper h h (reflexivity h) (v ∘ q) s Q2).
Defined.

(** ** Descent through the Original Coequalizer

    Fix regularity [E] and any given kernel cone [H]. The descent keeps
    the original domain, quotient arrow and codomain. *)

(** ** 经原余等化子的下降

    固定正规性 [E] 及任意给定核锥 [H]。下降保留原定义域、商箭头及余域。 *)

Section RegularKernelDescent.
Context {C : Cat} {A B K : C} {e : Hom A B}
  (E : is_regular_epi e) {u v : Hom K A} (H : is_pullback e e K u v).
Context {Z : C} (h : Hom A Z) (L : h ∘ u ≈ h ∘ v).

(** Read the same original coequalizer mediator after transporting its law. *)

(** 运输其定律后读取同一原余等化中介。 *)

Definition regular_epi_kernel_descend : Hom B Z.
Proof.
  destruct E as [X [r [s F]]].
  exact ((snd F Z h (kernel_pair_coequalizing H h L r s (fst F))).1 : Hom B Z).
Defined.

(** The original coequalizer equation gives beta. *)

(** 原余等化子方程给出 beta。 *)

Theorem regular_epi_kernel_descend_beta : regular_epi_kernel_descend ∘ e ≈ h.
Proof.
  unfold regular_epi_kernel_descend. destruct E as [X [r [s F]]].
  exact (this (snd F Z h _).2).
Qed.

(** Existing regular-epi cancellation gives uniqueness. *)

(** 已有正规满态消去律给出唯一性。 *)

Theorem regular_epi_kernel_descend_unique (d : Hom B Z) (D : d ∘ e ≈ h)
  : d ≈ regular_epi_kernel_descend.
Proof. apply (regular_epi_epi E). rewrite D, regular_epi_kernel_descend_beta. reflexivity. Qed.

End RegularKernelDescent.

(** ** The Given Kernel Candidate and Comparisons

    Repackage the original descent as a candidate coequalizer of the
    supplied legs. Compare independent choices only by specified Hom equality. *)

(** ** 给定核候选与比较

    将原下降打包为给定两条腿的候选余等化子，仅用指定 Hom 相等比较独立选择。 *)

Section RegularKernelUniversal.
Context {C : Cat} {A B K : C} {e : Hom A B}
  (E : is_regular_epi e) {u v : Hom K A} (H : is_pullback e e K u v).

(** The original arrow coequalizes this kernel pair with its original target. *)

(** 原箭头以原目标余等化此核对。 *)

Definition regular_epi_kernel_coequalizer : is_coequalizer u v B e.
Proof.
  split; [exact (fst H) |].
  intros Z h L. exists (regular_epi_kernel_descend E H h L). split.
  - exact (regular_epi_kernel_descend_beta E H h L).
  - intros d D. exact (regular_epi_kernel_descend_unique E H h L d D).
Defined.

(** Independent regularity and kernel data respect equal input arrows;
    no equality of their native vertices, pairs or law witnesses is used. *)

(** 独立正规性和核数据保持输入箭头相等，不使用其原生顶点、平行对或律见证相等。 *)

Theorem regular_epi_kernel_descend_congr (E' : is_regular_epi e)
    {K' Z : C} {u' v' : Hom K' A} (H' : is_pullback e e K' u' v')
    (h h' : Hom A Z) (L : h ∘ u ≈ h ∘ v) (L' : h' ∘ u' ≈ h' ∘ v')
    (F : h ≈ h')
  : regular_epi_kernel_descend E H h L ≈ regular_epi_kernel_descend E' H' h' L'.
Proof. apply (regular_epi_epi E). rewrite !regular_epi_kernel_descend_beta. exact F. Qed.

(** Postcomposition is natural for any supplied input boundary. *)

(** 对任意给定输入边界，后合成满足自然性。 *)

Theorem regular_epi_kernel_descend_naturality {Z W : C}
    (h : Hom A Z) (L : h ∘ u ≈ h ∘ v)
    (h' : Hom A W) (L' : h' ∘ u ≈ h' ∘ v)
    (t : Hom Z W) (F : h' ≈ t ∘ h)
  : regular_epi_kernel_descend E H h' L' ≈ t ∘ regular_epi_kernel_descend E H h L.
Proof.
  apply (regular_epi_epi E). transitivity h'; [apply regular_epi_kernel_descend_beta |].
  rewrite F. symmetry. rewrite comp_assoc, regular_epi_kernel_descend_beta. reflexivity.
Qed.

End RegularKernelUniversal.
