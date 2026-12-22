From Cats Require Export
  Instance.Set.Simplicial.Cocycle.Sieve
  Instance.Set.Simplicial.Coskeletal.
From Cats Require Import
  Instance.Set.Simplicial.BoundaryCoverage.

(** * Three-Coskeletality of Normalized Two-Cocycles

    A complete boundary above dimension three contains every triangle
    and tetrahedron. The existing sieve reconstruction therefore extends
    it uniquely. Only a coefficient monoid is needed; no inverses,
    commutativity or Kan choices enter the construction. *)

(** * 归一化二 Cocycle 的三余骨架性

    严格高于三维的完整边界包含全部三角形与四面体，因此已有筛重构给出唯一
    延拓。构造只要求系数幺半群，不要求逆、交换性或 Kan 选择。 *)

(** Retain the reconstructed simplex and the full unique boundary fiber.
    This is an explicit choice, not a global model instance. *)

(** 保留重构单形及完整的唯一边界纤维。这是显式选择，不是全局模型实例。 *)

Program Definition two_cocycle_IsCoskeletal@{u p +} (M : Monoid)
  : IsCoskeletal (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) 3
  :=
  {|coskeletal_boundary_universal n b :=
      cocycle_sieve_universal (BoundarySieve (S (3 + n))) b
        (boundary_low_member (S n) 2 (le_n 2))
        (boundary_tetrahedron_member n)
  |}.

(** ** The Tetrahedral Boundary Obstruction

    The four face coefficients of a three-simplex satisfy the original
    cocycle equation. This necessary condition does not assume any
    selected fillers. *)

(** ** 四面体边界障碍

    三单形的四个面系数满足原 cocycle 方程。这个必要条件不要求任何选定填充。 *)

Section TetrahedralObstruction.
Universes u p.
Context {M : Monoid}.
Local Open Scope algebra_scope.
Local Open Scope ordinal_scope.

(** Read the tetrahedron law in the actual four face restrictions. *)

(** 在实际的四个面限制中读取四面体律。 *)

Lemma two_cocycle_face_equation
    (x : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) 3)
  : two_cocycle_triangle_value_resp (d[Z²(M); 2; fin_first⁺⁺⁺] x) ⋅
      two_cocycle_triangle_value_resp (d[Z²(M); 2; fin_first⁺] x) ≈S
    two_cocycle_triangle_value_resp (d[Z²(M); 2; fin_first] x) ⋅
      two_cocycle_triangle_value_resp (d[Z²(M); 2; fin_first⁺⁺] x).
Proof.
  pose (c := lower x).
  pose (a := ordinal_step (n := 3) fin_first).
  pose (b := ordinal_step (n := 3) (fin_next fin_first)).
  pose (d := ordinal_step (n := 3) (fin_next (fin_next fin_first))).
  transitivity (c⟦a, b⟧₂ ⋅ c⟦b ∘ a, d⟧₂).
  - apply (@bop_proper _ (Magma_hasMagma M)); cbn;
      apply two_cocycle_triangle_proper; exact tt.
  - transitivity (c⟦b, d⟧₂ ⋅ c⟦a, d ∘ b⟧₂).
    + apply two_cocycle_tetrahedron.
    + apply (@bop_proper _ (Magma_hasMagma M)); cbn;
        apply two_cocycle_triangle_proper; exact tt.
Qed.

End TetrahedralObstruction.
