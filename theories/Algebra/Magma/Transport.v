From Cats Require Export
  Algebra.Magma.Core.

#[local]
Open Scope algebra_scope.

(** * Transporting a Multiplication

    Given respectful maps [f : B →r A] and [g : A →r B], multiply in
    [B] by moving both inputs to [A], multiplying there, and
    returning with [g]. This raw operation needs no inverse
    equation. Stronger structures reuse this exact magma in their
    respective transport modules. *)

(** * 运输乘法

    给定保相等映射 [f : B →r A] 和 [g : A →r B]，
    用 [f] 将两个输入送到 [A] 中相乘，再用 [g] 返回 [B]。
    这一步无须逆方程。更强结构的运输原样复用此原群。 *)

(** ** Two Maps between Independent Setoids

    The carriers and their equalities have independent sizes.
    Once [A], [f] and [g] are fixed, use the transported product
    on [B] only within this section. *)

(** ** 独立广集之间的两个映射

    两个载体及其相等关系的大小相互独立。
    固定 [A]、[f] 和 [g] 后，仅本节默认使用 [B] 上的运输乘法。 *)

Section Transport.
Context (A : Magma) {B : SetC}
  (f : B →r A) (g : A →r B).

(** The transported operation is [g (f x ⋅ f y)]. Its respectfulness
    uses only the two supplied maps and the original operation. *)

(** 运输后的运算为 [g (f x ⋅ f y)]，
    其保相等性只使用给定两映射及原运算。 *)

#[program]
Definition MagmaTransport
  : Magma
  := MakeMagma B
    {|bop x y := g (f x ⋅ f y)
    ; bop_proper := _
    |}.
Next Obligation.
  intros x x' Hx y y' Hy. apply (func_proper g).
  apply bop_proper; apply (func_proper f); assumption.
Defined.

#[local]
Canonical MagmaTransport.

(** If [f] recovers elements returned by [g], it preserves the
    transported product. Only this pointwise equation is needed;
    there is no equality of functions or their preservation fields.

    The square below uses specified equality in [A]. *)

(** 若 [f] 恢复经 [g] 返回的元素，它就保持运输后的乘积。
    这里只需逐点方程，不比较函数或保相等字段；
    下图的交换指 [A] 中指定的广集相等。 *)

(** @lang both
%\begin{center}
\begin{tikzcd}[column sep=large,row sep=large]
B\times B \arrow[r, "\mu_B"] \arrow[d, "f\times f"'] &
B \arrow[d, "f"] \\
A\times A \arrow[r, "\mu_A"'] & A
\end{tikzcd}
\end{center}%
*)

Lemma magma_transport_map_bop
    (Hfg : f ∘r g ≈f id_resp) (x y : B)
  : f (x ⋅ y) ≈S f x ⋅ f y.
Proof. exact (Hfg (f x ⋅ f y)). Defined.

End Transport.
