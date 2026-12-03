From Cats Require Export
  Instance.Set.Simplicial.Boundary.
From Cats.Set Require Import
  OrdinalAvoidance.

Local Open Scope ordinal_scope.

(** * Tetrahedra in Higher Boundaries

    A shape with four vertices omits a position in every simplex of
    dimension at least four. The retained factorization is computational;
    repeated vertices are allowed. *)

(** * 高维边界中的四面体

    四顶点形状在每个至少四维的单形中都省略一个位置。保留的分解可计算，
    并允许顶点重复。 *)

(** Every tetrahedron operator, including a degenerate one, belongs to
    the boundary above dimension three. *)

(** 严格高于三维时，每个四面体算子（包括退化算子）都属于边界。 *)

Definition boundary_tetrahedron_member (n : nat)
    (f : (@Hom Δ) 3 (S (S (S (S n)))))
  : f ∈Sv BoundarySieve (S (S (S (S n)))).
Proof.
  destruct (fin_avoid_quadruple (f fin_first) (f (fin_first⁺))
    (f (fin_first⁺⁺)) (f (fin_first⁺⁺⁺)))
    as [i [H0 [H1 [H2 H3]]]].
  apply (boundary_member_of_omission i f).
  intros [[] | [[] | [[] | [[] | []]]]] E;
    [apply H0 | apply H1 | apply H2 | apply H3]; symmetry; exact E.
Defined.
