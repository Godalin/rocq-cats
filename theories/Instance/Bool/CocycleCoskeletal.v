From Cats Require Export
  Instance.Bool.CocycleModel
  Instance.Set.Simplicial.Cocycle.Coskeletal.
From Cats Require Import
  Instance.Set.Simplicial.FaceGluing.

Local Open Scope ordinal_scope.

(** * A Sharp Coskeletal Cutoff for Boolean Cocycles

    The selected three-coskeletal structure reconstructs complete higher
    boundaries. In dimension three, four triangles may have compatible
    edges but violate the tetrahedron equation. Such a boundary cannot
    be filled, so this actual model is not two-coskeletal. *)

(** * Boolean Cocycle 的精确余骨架界

    选定的三余骨架结构重构高维完整边界。在三维，四个三角形虽可具有相容
    的边，却违反四面体方程。这种边界无法填充，因此实际模型不是二余骨架的。 *)

(** Select the structure explicitly, without registering a default. *)

(** 显式选取结构，不注册默认实例。 *)

Definition BoolCocycleModel_IsCoskeletal
  : IsCoskeletal BoolCocycleModel 3
  := two_cocycle_IsCoskeletal BoolS_Monoid.

(** One face has coefficient true; the remaining three have coefficient false. *)

(** 一个面的系数为真，其余三个面的系数为假。 *)

Definition bool_obstructed_face (i : Ordinal 3) : BoolCocycleModel 2
  := match i with
     | inl _ => bool_cocycle_triangle
     | inr _ => bool_cocycle_unit_triangle
     end.

(** All overlaps are edges, which agree independently of the coefficients. *)

(** 所有交叠都是边，不依赖系数便相等。 *)

Lemma bool_obstructed_faces_overlap (j k : Ordinal 3) (E : ¬ j = k)
  : d[BoolCocycleModel; 1; coface_intersection_index j k E]
      (bool_obstructed_face j) ≈S
    d[BoolCocycleModel; 1; coface_intersection_index k j
      (λ F, E (symmetry F))] (bool_obstructed_face k).
Proof. apply two_cocycle_one_unique. Qed.

(** Descend the compatible faces to the entire actual boundary sieve. *)

(** 将相容面下降为整个实际边界筛上的映射。 *)

Definition BoolObstructedBoundary : BoundaryS BoolCocycleModel 3
  := BoundaryFacesN BoolCocycleModel 1 bool_obstructed_face
      bool_obstructed_faces_overlap.

(** Its four face coefficients compute to the incompatible tuple. *)

(** 其四个面系数计算为不相容的四元组。 *)

Lemma bool_obstructed_boundary_values (j : Ordinal 3)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (face∂[j] BoolObstructedBoundary) =
      match j with inl _ => true | inr _ => false end.
Proof.
  transitivity (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
    (bool_obstructed_face j)).
  - apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolS_Monoid))). apply boundary_faces_β.
  - destruct j as [[] | j]; reflexivity.
Qed.

(** A filler would violate the original cocycle equation. *)

(** 填充将违反原 cocycle 方程。 *)

Lemma bool_obstructed_boundary_no_filler (x : BoolCocycleModel 3)
  : ¬ is_boundary_filler BoolObstructedBoundary x.
Proof.
  intro H.
  assert (E : ∀ j : Ordinal 3,
    two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (d[BoolCocycleModel; 2; j] x) =
      match j with inl _ => true | inr _ => false end).
  { intro j. transitivity (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (face∂[j] BoolObstructedBoundary)).
    - apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := BoolS_Monoid))). exact (fst (boundary_filler_faces_iff _ _) H j).
    - apply bool_obstructed_boundary_values. }
  pose proof (two_cocycle_face_equation x) as Q.
  change (xorb
    (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (d[BoolCocycleModel; 2; fin_first⁺⁺⁺] x))
    (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (d[BoolCocycleModel; 2; fin_first⁺] x)) = xorb
    (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (d[BoolCocycleModel; 2; fin_first] x))
    (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (d[BoolCocycleModel; 2; fin_first⁺⁺] x))) in Q.
  rewrite (E fin_first), (E (fin_first⁺)), (E (fin_first⁺⁺)),
    (E (fin_first⁺⁺⁺)) in Q.
  discriminate Q.
Qed.

(** The three-coskeletal bound cannot be lowered to two for this model. *)

(** 对此模型，三余骨架界不能降低到二。 *)

Lemma bool_cocycle_not_two_coskeletal
  : ¬ IsCoskeletal BoolCocycleModel 2.
Proof.
  intro H.
  destruct (@coskeletal_boundary_universal _ 2 H 0 BoolObstructedBoundary)
    as [x U].
  exact (bool_obstructed_boundary_no_filler x (this U)).
Qed.
