From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.RegularEpi
  Cat.RegularEpiKernelPair
  Topos.Sub
  Topos.EffectiveEpi.

(** * Comparing Original Regular Descent with Topos Descent

    The classifier-selected descent remains unchanged. Compare it with
    descent through any supplied regularity witness only by Hom equality. *)

(** * 比较原正规下降与拓扑斯下降

    分类子选定的下降保持不变，仅用 Hom 相等将其与任意给定正规性见证的下降比较。 *)

Section ToposRegularKernelComparison.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {A B K : C} {e : Hom A B} (E : is_regular_epi e)
  {u v : Hom K A} (H : is_pullback e e K u v).

(** Both original mediators satisfy the same specified source boundary. *)

(** 两个原中介满足同一指定源边界。 *)

Theorem regular_kernel_descend_topos {Z : C} (h : Hom A Z) (L : h ∘ u ≈ h ∘ v)
  : regular_epi_kernel_descend E H h L ≈ epi_descend H (regular_epi_epi E) h L.
Proof.
  apply (regular_epi_epi E).
  rewrite regular_epi_kernel_descend_beta, epi_descend_beta. reflexivity.
Qed.

End ToposRegularKernelComparison.
