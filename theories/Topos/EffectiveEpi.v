From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Morphism
  Cat.Coequalizer
  Topos.Sub
  Topos.Exists
  Topos.ImageStability
  Topos.PredicateDescent
  Topos.Coproduct
  Topos.EpiDescent.

Import Cats.Cat.Exponential.Core.

(** * Descent of Arrows along Epimorphisms

    Fix named terminal, classifier, pullback, product and relative exponential
    choices. Descend the predicate obtained by uncurrying double evaluation,
    then use its monicity and the existing epi/mono diagonal. No new quotient
    or kernel-pair choice is introduced. *)

(** * 沿满态射的箭头下降

    固定具名终对象、分类子、拉回、积及相对指数选择。将双重求值反柯里化所得
    谓词下降，再使用其单态性和已有满／单对角构造。不引入新的商或核对选择。 *)

Section EffectiveEpi.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B K : C} {e : Hom A B} {u v : Hom K A}
  (H : is_pullback e e K u v) (E : is_epi e).

(** ** Parameterized Descent

    Retain the supplied kernel cone when comparing first coordinates in
    the ambient self-pullback of the parameterized base map. *)

(** ** 带参数下降

    在带参数基底映射的环境自拉回中比较第一坐标时，保留给定核锥。 *)

Context {Z : C} (h : Hom A Z) (L : h ∘ u ≈ h ∘ v).

(** The supplied kernel mediator transports the coequalizing equation
    to any two generalized arrows over the same base. *)

(** 给定核中介将余等化方程传递到基底相同的任意两条广义箭头。 *)

Local Theorem kernel_respects {Q : C} (x y : Hom Q A)
    (F : e ∘ x ≈ e ∘ y) : h ∘ x ≈ h ∘ y.
Proof.
  destruct (snd H Q x y F) as [k [[H1 H2] Hu]].
  rewrite <- H1, <- H2, <- !comp_assoc, L. reflexivity.
Qed.

Let T := Ω ^ Z.
Let p : Hom (A × T) (B × T) := e × id[T].
Let g : Hom A (Ω ^ T) := ToposDoubleDualMono Z ∘ h.
Let q : Hom (A × T) Ω := uncurry g.

(** The parameterized predicate is invariant under the ambient self-pullback;
    its first-coordinate comparison still uses the supplied kernel mediator. *)

(** 带参数谓词在环境自拉回下不变；其第一坐标比较仍使用给定核中介。 *)

Local Theorem parameter_invariant
  : q ∘ pb1 p p ≈ q ∘ pb2 p p.
Proof.
  set (s := pb1 p p) in *.
  set (t := pb2 p p) in *.
  pose (F := pullback_comm (f := p) (g := p)).
  assert (P1 : (π1 : Hom (B × T) B) ∘ p ≈ e ∘ π1).
  { unfold p. rewrite cross_η, product_β1. reflexivity. }
  assert (P2 : (π2 : Hom (B × T) T) ∘ p ≈ π2).
  { unfold p. rewrite cross_η, product_β2, comp_id_l. reflexivity. }
  assert (F1 : e ∘ (π1 ∘ s) ≈ e ∘ (π1 ∘ t)).
  { pose (J := comp_l (π1 : Hom (B × T) B) F).
    rewrite <- !comp_assoc, P1, !comp_assoc in J. exact J. }
  assert (F2 : π2 ∘ s ≈ π2 ∘ t).
  { pose (J := comp_l (π2 : Hom (B × T) T) F).
    rewrite <- !comp_assoc, P2 in J. exact J. }
  pose (J := kernel_respects _ _ F1).
  unfold q, uncurry, g.
  rewrite !comp_assoc, cross_η, !product_comp_r, !comp_assoc, !comp_id_l.
  apply comp_proper; [reflexivity |].
  apply product_pair_proper.
  - transitivity (ToposDoubleDualMono Z ∘ (h ∘ (π1 ∘ s))).
    + exact (comp_assoc _ _ _).
    + transitivity (ToposDoubleDualMono Z ∘ (h ∘ (π1 ∘ t))).
      * exact (comp_l (ToposDoubleDualMono Z) J).
      * symmetry. exact (comp_assoc _ _ _).
  - exact F2.
Qed.

(** Transpose the existing existential predicate; do not choose a new map. *)

(** 转置已有存在谓词，不另选映射。 *)

Definition epi_descent_double_dual : Hom B (Ω ^ T) := ƛ (∃Ω[p] q).

(** Predicate descent and the original currying laws give its boundary. *)

(** 谓词下降和原柯里化定律给出其边界。 *)

Theorem epi_descent_double_dual_beta
  : epi_descent_double_dual ∘ e ≈ ToposDoubleDualMono Z ∘ h.
Proof.
  unfold epi_descent_double_dual. apply exp_ext.
  rewrite exp_uncurry_comp_r, exp_β.
  exact (predicate_descent_beta (pullback_universal (f := p) (g := p)) q
    parameter_invariant).
Qed.

(** ** Descent into the Original Target

    The monic double-dual evaluation and the epimorphism form a commuting
    square. Its stored diagonal returns an arrow into the original target. *)

(** ** 下降到原目标

    单态双对偶求值与满态射组成交换方形。其所存对角箭头返回原目标中的箭头。 *)

(** Retain the classifier-selected epi/mono diagonal as the descent map. *)

(** 保留分类子选定的满／单对角箭头作为下降映射。 *)

Definition epi_descend : Hom B Z
  := epi_descent e E (ToposDoubleDualMono Z) h epi_descent_double_dual
      (symmetry epi_descent_double_dual_beta).

(** The descended arrow recovers the supplied coequalizing arrow. *)

(** 下降箭头恢复给定余等化箭头。 *)

Theorem epi_descend_beta : epi_descend ∘ e ≈ h.
Proof. apply epi_descent_top. Qed.

(** The same diagonal retains the boundary into the double-dual object. *)

(** 同一对角箭头保留进入双对偶对象的边界。 *)

Theorem epi_descend_double_dual
  : ToposDoubleDualMono Z ∘ epi_descend ≈ epi_descent_double_dual.
Proof. apply epi_descent_bottom. Qed.

(** Epimorphic cancellation gives uniqueness without comparing law witnesses. *)

(** 满态消去给出唯一性，不比较律见证。 *)

Theorem epi_descend_unique (d : Hom B Z) (D : d ∘ e ≈ h)
  : d ≈ epi_descend.
Proof. apply E. rewrite D, epi_descend_beta. reflexivity. Qed.

End EffectiveEpi.

(** ** Universality and Comparison

    With the same named choices and a supplied kernel pair of an epi,
    expose the existing coequalizer candidate. Compare descent maps only
    by their specified boundary, including independent kernel choices. *)

(** ** 泛性质与比较

    在相同具名选择及给定满态核对下，给出既有余等化子候选。仅以指定边界
    比较下降映射，也允许独立的核选择。 *)

Section EffectiveEpiUniversal.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B K : C} {e : Hom A B} {u v : Hom K A}
  (H : is_pullback e e K u v) (E : is_epi e).

(** The original epi, with its original target, coequalizes its supplied
    kernel pair using the very same transparent descent. *)

(** 原满态射以原目标余等化给定核对，使用完全相同的透明下降映射。 *)

Definition epi_kernel_pair_coequalizer : is_coequalizer u v B e.
Proof.
  split; [exact (fst H) |].
  intros Z h L. exists (epi_descend H E h L). split.
  - exact (epi_descend_beta H E h L).
  - intros d D. exact (epi_descend_unique H E h L d D).
Defined.

(** Independently supplied kernel vertices give the same descended arrow
    in Hom equality, without identifying vertices or mediators. *)

(** 独立给定的核顶点给出 Hom 相等的下降箭头，不识别顶点或中介。 *)

Theorem epi_descend_choice {Z K' : C} {u' v' : Hom K' A}
    (H' : is_pullback e e K' u' v') (h : Hom A Z)
    (L : h ∘ u ≈ h ∘ v) (L' : h ∘ u' ≈ h ∘ v')
  : epi_descend H E h L ≈ epi_descend H' E h L'.
Proof. apply E. rewrite !epi_descend_beta. reflexivity. Qed.

(** Equal input arrows give equal descents even with distinct kernel-law
    witnesses; respectfulness is derived, not an extra hypothesis. *)

(** 即使核律见证不同，相等输入箭头仍给出相等下降；保相等性由定律导出，
    而非额外假设。 *)

Theorem epi_descend_congr {Z : C} (h h' : Hom A Z)
    (L : h ∘ u ≈ h ∘ v) (L' : h' ∘ u ≈ h' ∘ v)
    (F : h ≈ h')
  : epi_descend H E h L ≈ epi_descend H E h' L'.
Proof. apply E. rewrite !epi_descend_beta. exact F. Qed.

(** A specified postcomposition boundary gives naturality; the two kernel
    equations need not be the same native witness. *)

(** 指定后合成边界给出自然性；两条核方程无需为同一原生见证。 *)

Theorem epi_descend_naturality {Z W : C}
    (h : Hom A Z) (L : h ∘ u ≈ h ∘ v)
    (h' : Hom A W) (L' : h' ∘ u ≈ h' ∘ v)
    (t : Hom Z W) (F : h' ≈ t ∘ h)
  : epi_descend H E h' L' ≈ t ∘ epi_descend H E h L.
Proof.
  apply E. transitivity h'; [apply epi_descend_beta |].
  rewrite F. symmetry. rewrite comp_assoc, epi_descend_beta. reflexivity.
Qed.

End EffectiveEpiUniversal.
