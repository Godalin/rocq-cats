From Cats Require Export
  Cat.Monoidal.Monoidal.
From Cats Require Import
  Cat.Isomorphism.

Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * Unit Coherence

    Derive the outer unit triangles from the middle triangle and the
    pentagon. They allow tensor recursion without strict unit laws. *)

(** * 单位相干性

    由中间三角形和五边形导出两侧的单位三角形，从而在张量递归时不需要
    严格单位律。 *)

Section UnitCoherence.
Context {C : Cat} `{MC : !HasMonoidal C}.

Lemma tensor_map_assoc {A B D A' B' D' : C}
    (f : Hom A A') (g : Hom B B') (h : Hom D D')
  : α[A'; B'; D'] ∘ ((f ⊗ g) ⊗ h)
    ≈ (f ⊗ (g ⊗ h)) ∘ α[A; B; D].
Proof. apply tensor_assoc_sequence_natural. Qed.

Lemma tensor_map_unitor_l {A B : C} (f : Hom A B)
  : λ[B] ∘ (id ⊗ f) ≈ f ∘ λ[A].
Proof. exact (nat_naturality TensorUnitorLIsoN.1 f). Qed.

Lemma tensor_map_unitor_r {A B : C} (f : Hom A B)
  : ρ[B] ∘ (f ⊗ id) ≈ f ∘ ρ[A].
Proof. exact (nat_naturality TensorUnitorRIsoN.1 f). Qed.

Lemma tensor_id_l_comp (A : C) {B D E : C} (g : Hom D E) (f : Hom B D)
  : id[A] ⊗ (g ∘ f) ≈ (id ⊗ g) ∘ (id ⊗ f).
Proof. rewrite <- tensor_map_comp, comp_id_l. reflexivity. Qed.

Lemma tensor_id_r_comp (A : C) {B D E : C} (g : Hom D E) (f : Hom B D)
  : (g ∘ f) ⊗ id[A] ≈ (g ⊗ id) ∘ (f ⊗ id).
Proof. rewrite <- tensor_map_comp, comp_id_l. reflexivity. Qed.

Local Lemma cancel_tensor {A B D : C} (Z : C) (i : A ≅ B)
    {f g : Hom (B ⊗ Z) D}
    (E : f ∘ (i.1 ⊗ id) ≈ g ∘ (i.1 ⊗ id))
  : f ≈ g.
Proof.
  exact (iso_cancel_r (fmap (AtRF tensorF Z) i.1;
    fct_is_iso (AtRF tensorF Z) i.1 i.2) E).
Qed.

(** The left unit acts on the first factor. *)

(** 左单位作用在第一个因子上。 *)

Lemma tensor_unitor_l_tensor (A B : C)
  : λ[A ⊗ B] ∘ α[𝐈; A; B] ≈ λ[A] ⊗ id[B].
Proof.
  apply (iso_cancel_r (tensor_unitor_l _)).
  rewrite <- !tensor_map_unitor_l. apply comp_proper; [reflexivity |].
  apply (iso_cancel_r (tensor_assoc 𝐈 (𝐈 ⊗ A) B)).
  rewrite tensor_id_l_comp, comp_assoc.
  apply (cancel_tensor B (tensor_assoc 𝐈 𝐈 A)).
  rewrite !comp_assoc, <- tensor_pentagon.
  rewrite <- comp_assoc, tensor_map_triangle.
  rewrite <- (comp_assoc (id[𝐈] ⊗ (λ[A] ⊗ id[B]))%hom),
    <- tensor_map_assoc, comp_assoc, <- tensor_map_comp,
    tensor_map_triangle, comp_id_l.
  rewrite <- (tensor_map_id A B). symmetry. apply tensor_map_assoc.
Qed.

(** The right unit acts on the last factor. *)

(** 右单位作用在最后一个因子上。 *)

Lemma tensor_unitor_r_tensor (A B : C)
  : (id ⊗ ρ[B]) ∘ α[A; B; 𝐈] ≈ ρ[A ⊗ B].
Proof.
  apply (iso_cancel_r (tensor_unitor_r _)).
  rewrite <- !tensor_map_unitor_r. apply comp_proper; [reflexivity |].
  apply (iso_cancel_l (tensor_assoc A B 𝐈)).
  rewrite tensor_id_r_comp, <- tensor_map_triangle.
  rewrite <- (tensor_map_id A B), <- !comp_assoc,
    !tensor_map_assoc, !comp_assoc, tensor_pentagon.
  rewrite <- (comp_assoc (id[A] ⊗ (id[B] ⊗ λ[𝐈]))%hom),
    <- tensor_map_comp, tensor_map_triangle, comp_id_l.
  reflexivity.
Qed.

(** The two ways to remove a unit from a pair of units agree. *)

(** 从一对单位中消去任一单位所得的态射相等。 *)

Lemma tensor_unit_coincide : λ[𝐈] ≈ ρ[𝐈].
Proof.
  apply (iso_cancel_r (tensor_unitor_r _)).
  rewrite <- !tensor_map_unitor_r. apply comp_proper; [reflexivity |].
  rewrite <- tensor_unitor_l_tensor, <- tensor_map_triangle.
  apply comp_proper; [| reflexivity].
  apply (iso_cancel_l (tensor_unitor_l _)).
  symmetry. apply tensor_map_unitor_l.
Qed.

End UnitCoherence.
