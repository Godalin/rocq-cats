From Cats Require Export Instance.Set.Simplicial.Cocycle.CoefficientInverses.

(** * Detecting Selected Inverses on Triangles *)

(** * 在三角形上检测选定逆 *)

(** ** Identity Detection

    Fix a coefficient monoid and independent ambient sizes. Recovery
    detects equality to identity by its action on triangle labels. *)

(** ** 恒等检测

    固定系数幺半群及独立环境大小。恢复通过三角形标签作用检测恒等相等。 *)

Section IdentityDetection.
Universes u p.
Context {M : Monoid}
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M)).

(** The criterion concerns specified action equality, not record equality. *)

(** 此判据涉及指定作用相等，而非记录相等。 *)

Lemma cocycle_identity_action_iff
  : a ≈N IdN ↔ (∀ x : M, @fmap _ _ (CocycleRecoveredF a) tt tt x ≈S x).
Proof.
  split.
  - intros E x. transitivity (two_cocycle_triangle_value_resp
      (two_cocycle_triangle_resp (M := M) x)).
    + apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := M))).
      exact (E 2 (two_cocycle_triangle_resp x)).
    + exact (two_cocycle_triangle_β (M := M) x).
  - intro E. transitivity (CocycleCoefficientN (CocycleRecoveredF a)).
    + symmetry. apply cocycle_map_recovery_η.
    + transitivity (CocycleCoefficientN (IdF : Fct B(M) B(M))).
      * apply (snd (cocycle_coefficient_eq_iff (CocycleRecoveredF a) (IdF : Fct B(M) B(M)))). exact E.
      * apply cocycle_coefficient_id.
Qed.

End IdentityDetection.

(** ** A Fixed Pair of Actual Maps

    Fix both maps before asking for inverses. The criterion retains the
    supplied reverse map, rather than replacing it with a coefficient image. *)

(** ** 固定的一对实际映射

    在询问逆之前固定两个映射。判据保留给定反向映射，而不将其换为系数像。 *)

Section FixedPair.
Universes u p.
Context {M N : Monoid}
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (b : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M)).

(** A left inverse equation is detected on recovered coefficient labels. *)

(** 左逆方程可在恢复系数标签上检测。 *)

Lemma cocycle_left_inverse_action_iff
  : (b ∘Nv a) ≈N IdN ↔
      (∀ x : M, @fmap _ _ (CocycleRecoveredF b) tt tt
        (@fmap _ _ (CocycleRecoveredF a) tt tt x) ≈S x).
Proof.
  split.
  - intros E x. transitivity (@fmap _ _ (CocycleRecoveredF (b ∘Nv a)) tt tt x).
    + symmetry. apply cocycle_recovered_comp.
    + exact (fst (cocycle_identity_action_iff _) E x).
  - intro E. apply (snd (cocycle_identity_action_iff _)). intro x.
    transitivity (@fmap _ _ (CocycleRecoveredF b) tt tt
      (@fmap _ _ (CocycleRecoveredF a) tt tt x)).
    + apply cocycle_recovered_comp.
    + apply E.
Qed.

(** Two action equations construct actual cylinders with this same inverse. *)

(** 两条作用方程以此同一个逆构造实际柱。 *)

Definition cocycle_inverse_of_actions
    (L : ∀ x : M, @fmap _ _ (CocycleRecoveredF b) tt tt
      (@fmap _ _ (CocycleRecoveredF a) tt tt x) ≈S x)
    (R : ∀ x : N, @fmap _ _ (CocycleRecoveredF a) tt tt
      (@fmap _ _ (CocycleRecoveredF b) tt tt x) ≈S x)
  : is_cocycle_homotopy_equiv a.
Proof.
  apply (cocycle_is_iso_homotopy_equiv a).
  exists b. split.
  - exact (snd (cocycle_left_inverse_action_iff) L).
  - apply (snd (cocycle_identity_action_iff _)). intro x.
    transitivity (@fmap _ _ (CocycleRecoveredF a) tt tt
      (@fmap _ _ (CocycleRecoveredF b) tt tt x)).
    + apply cocycle_recovered_comp.
    + apply R.
Defined.

End FixedPair.
