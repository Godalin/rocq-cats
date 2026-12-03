From Cats Require Export
  Instance.Set.Simplicial.Cocycle.AutomorphismAction
  Instance.Set.Simplicial.Cocycle.Invertibility.
From Cats Require Import Algebra.Group.Category Cat.Isomorphism.

Local Open Scope algebra_scope.

(** * The Image of the Faithful Coefficient Action

    Full-faithful coefficient functors give actual automorphisms, and each
    actual automorphism recovers such a functor. All comparisons use action
    equality; neither functor records nor selected inverse proofs are equated. *)

(** * 忠实系数作用的像

    全忠实系数函子给出实际自同构，每个实际自同构也恢复出这样的函子。
    所有比较使用作用相等，不识别函子记录或选定逆的证明。 *)

(** ** Fixed Coefficients and Model Bounds

    Fix the original monoid and independent model bounds. The group is the
    existing actual automorphism group, with no new morphism hierarchy. *)

(** ** 固定系数及模型上界

    固定原幺半群及独立模型上界；群是已有实际自同构群，不添加新的态射层次。 *)

Section ActionImage.
Universes h e l u p.
Context (M : Monoid@{h e l}).
Let G := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Let A : Fct B(G) SetCat@{h e _ _} := CocycleAutActionF M.

(** The coefficient criterion retains the supplied fullness preimages. *)

(** 系数判据保留给定满性原像。 *)

Definition CocycleAutOfCoefficients (F : Fct B(M) B(M)) (H : is_fully_faithful F) : G
  := CocycleAutOfHomotopy (CocycleCoefficientN F)
      (cocycle_fully_faithful_coefficient_equiv F H).

(** Recovery reads the chosen inverse of the original actual automorphism. *)

(** 恢复读取原实际自同构的选定逆。 *)

Definition cocycle_aut_recovered_fully_faithful (f : G)
  : is_fully_faithful (CocycleRecoveredF f.1)
  := cocycle_equiv_recovered_fully_faithful f.1
      (cocycle_is_iso_homotopy_equiv f.1 f.2).

(** The constructed automorphism acts by the originally supplied coefficients. *)

(** 构造的自同构按原给定系数作用。 *)

Lemma cocycle_aut_coefficients_β (F : Fct B(M) B(M)) (H : is_fully_faithful F) (x : M)
  : @fmap _ _ A tt tt (CocycleAutOfCoefficients F H) x ≈S @fmap _ _ F tt tt x.
Proof. exact (cocycle_map_recovery_β F x). Qed.

(** Equal coefficient actions give equal group elements with independent
    fullness choices; the choices themselves are not compared. *)

(** 相等系数作用在独立满性选择下给出相等群元素，不比较这些选择本身。 *)

Lemma cocycle_aut_coefficients_eq (F F' : Fct B(M) B(M))
    (H : is_fully_faithful F) (H' : is_fully_faithful F')
    (E : ∀ x : M, @fmap _ _ F tt tt x ≈S @fmap _ _ F' tt tt x)
  : CocycleAutOfCoefficients F H ≈S CocycleAutOfCoefficients F' H'.
Proof.
  apply (cocycle_aut_action_faithful M tt tt). intro x.
  transitivity (@fmap _ _ F tt tt x); [apply cocycle_aut_coefficients_β |].
  transitivity (@fmap _ _ F' tt tt x); [apply E | symmetry; apply cocycle_aut_coefficients_β].
Qed.

(** Every actual automorphism is reconstructed in the group's specified equality. *)

(** 每个实际自同构在群的指定相等下被重构。 *)

Lemma cocycle_aut_coefficients_η (f : G)
  : CocycleAutOfCoefficients (CocycleRecoveredF f.1)
      (cocycle_aut_recovered_fully_faithful f) ≈S f.
Proof. exact (cocycle_map_recovery_η f.1). Qed.

(** A full-faithful functor has a computational actual action representative. *)

(** 全忠实函子具有可计算的实际作用代表。 *)

Definition cocycle_fully_faithful_action_image (F : Fct B(M) B(M)) (H : is_fully_faithful F)
  : ∃ f : G, ∀ x : M, @fmap _ _ A tt tt f x ≈S @fmap _ _ F tt tt x
  := (CocycleAutOfCoefficients F H; cocycle_aut_coefficients_β F H).

(** A specified representative supplies full preimages from its same stored inverse. *)

(** 指定代表从其同一所存逆提供满性原像。 *)

Definition cocycle_action_image_fully_faithful (F : Fct B(M) B(M))
    (H : ∃ f : G, ∀ x : M, @fmap _ _ A tt tt f x ≈S @fmap _ _ F tt tt x)
  : is_fully_faithful F.
Proof.
  destruct H as [f H].
  assert (E : f.1 ≈N (CocycleCoefficientN F :
    (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M))).
  { apply (snd (cocycle_recovered_action_eq_iff _ _)). intro x.
    transitivity (@fmap _ _ F tt tt x).
    - exact (H x).
    - symmetry. exact (cocycle_map_recovery_β F x). }
  exact (cocycle_coefficient_equiv_fully_faithful F
    (cocycle_is_iso_homotopy_equiv _
      (@is_iso_equiv (FctCat (Δ^op) SetCat@{u p _ _}) _ _ _ _ E f.2))).
Defined.

(** Complete image criterion without equality of coefficient functor records. *)

(** 不使用系数函子记录相等的完整像判据。 *)

Lemma cocycle_aut_action_image_iff (F : Fct B(M) B(M))
  : is_fully_faithful F ↔
      (∃ f : G, ∀ x : M, @fmap _ _ A tt tt f x ≈S @fmap _ _ F tt tt x).
Proof. split; [apply cocycle_fully_faithful_action_image | apply cocycle_action_image_fully_faithful]. Qed.

(** The recovered unit action is the original coefficient identity. *)

(** 恢复的单位作用是原系数恒等。 *)

Lemma cocycle_aut_recovered_unit (x : M)
  : @fmap _ _ (CocycleRecoveredF (1 : G).1) tt tt x ≈S x.
Proof. exact (two_cocycle_triangle_β (M := M) x). Qed.

(** Recovery reads multiplication as successive coefficient actions. *)

(** 恢复将乘法读为依次系数作用。 *)

Lemma cocycle_aut_recovered_comp (f g : G) (x : M)
  : @fmap _ _ (CocycleRecoveredF (g ⋅ f).1) tt tt x ≈S
      @fmap _ _ (CocycleRecoveredF g.1) tt tt (@fmap _ _ (CocycleRecoveredF f.1) tt tt x).
Proof. exact (cocycle_recovered_comp f.1 g.1 x). Qed.

(** The recovered selected inverse is a left inverse action. *)

(** 恢复的选定逆是左逆作用。 *)

Lemma cocycle_aut_recovered_inv_l (f : G) (x : M)
  : @fmap _ _ (CocycleRecoveredF (f⁻¹).1) tt tt
      (@fmap _ _ (CocycleRecoveredF f.1) tt tt x) ≈S x.
Proof. exact (cocycle_inverse_coefficient_l f.1 (cocycle_is_iso_homotopy_equiv f.1 f.2) x). Qed.

(** The same recovered inverse is a right inverse action. *)

(** 同一恢复逆是右逆作用。 *)

Lemma cocycle_aut_recovered_inv_r (f : G) (x : M)
  : @fmap _ _ (CocycleRecoveredF f.1) tt tt
      (@fmap _ _ (CocycleRecoveredF (f⁻¹).1) tt tt x) ≈S x.
Proof. exact (cocycle_inverse_coefficient_r f.1 (cocycle_is_iso_homotopy_equiv f.1 f.2) x). Qed.

End ActionImage.
