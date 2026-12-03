From Cats Require Export Instance.Set.Simplicial.Cocycle.Equivalence.

(** * Selected Coefficient Inverses

    Recover composition and inverse laws as equations of coefficient actions,
    rather than isomorphisms of single-object functors. *)

(** * 选定系数逆

    将复合与逆律恢复为系数作用的方程，而非单对象函子的同构。 *)

(** ** Recovery Laws

    Fix arbitrary coefficient monoids and independent ambient sizes. *)

(** ** 恢复定律

    固定任意系数幺半群及独立环境大小。 *)

Section RecoveryLaws.
Universes u p.
Context {M N P : Monoid}.
Context (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (b : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(P)).

(** Recovery preserves composition on coefficient actions. *)

(** 恢复在系数作用上保持复合。 *)

Lemma cocycle_recovered_comp (x : M)
  : @fmap _ _ (CocycleRecoveredF (b ∘Nv a)) tt tt x ≈S
      @fmap _ _ (CocycleRecoveredF b) tt tt
        (@fmap _ _ (CocycleRecoveredF a) tt tt x).
Proof.
  symmetry. apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := P))).
  apply (@func_proper _ _ (b 2)). apply two_cocycle_triangle_η.
Qed.

End RecoveryLaws.

(** ** Selected Inverse Actions

    Fix a model map and an actual two-sided homotopy inverse. The recovered
    inverse is taken from that same supplied map. *)

(** ** 选定逆作用

    固定模型映射及实际双侧同伦逆，恢复逆直接取自同一给定映射。 *)

Section InverseActions.
Universes u p.
Context {M N : Monoid}
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (H : is_cocycle_homotopy_equiv a).

(** The coefficient inverse selected by the supplied homotopy inverse. *)

(** 由给定同伦逆选定的系数逆。 *)

Definition CocycleInverseCoefficientF : Fct B(N) B(M)
  := CocycleRecoveredF H.1.

(** The left coefficient inverse law uses the actual left cylinder. *)

(** 系数左逆律使用实际左柱。 *)

Lemma cocycle_inverse_coefficient_l (x : M)
  : @fmap _ _ CocycleInverseCoefficientF tt tt
      (@fmap _ _ (CocycleRecoveredF a) tt tt x) ≈S x.
Proof.
  unfold CocycleInverseCoefficientF. destruct H as [g [L R]].
  transitivity (@fmap _ _ (CocycleRecoveredF (g ∘Nv a)) tt tt x).
  - symmetry. apply cocycle_recovered_comp.
  - transitivity (two_cocycle_triangle_value_resp
      ((IdN : Z²(M) ⇒ Z²(M)) 2 (two_cocycle_triangle_resp x))).
    + apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := M))).
      exact (fst (cocycle_all_map_homotopy_iff _ _) (cocycle_homotopy_map_step L) 2
        (two_cocycle_triangle_resp x)).
    + change (two_cocycle_triangle_value_resp (two_cocycle_triangle_resp x) ≈S x).
      apply two_cocycle_triangle_β.
Qed.

(** The right coefficient inverse law uses the actual right cylinder. *)

(** 系数右逆律使用实际右柱。 *)

Lemma cocycle_inverse_coefficient_r (x : N)
  : @fmap _ _ (CocycleRecoveredF a) tt tt
      (@fmap _ _ CocycleInverseCoefficientF tt tt x) ≈S x.
Proof.
  unfold CocycleInverseCoefficientF. destruct H as [g [L R]].
  transitivity (@fmap _ _ (CocycleRecoveredF (a ∘Nv g)) tt tt x).
  - symmetry. apply cocycle_recovered_comp.
  - transitivity (two_cocycle_triangle_value_resp
      ((IdN : Z²(N) ⇒ Z²(N)) 2 (two_cocycle_triangle_resp x))).
    + apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
      exact (fst (cocycle_all_map_homotopy_iff _ _) (cocycle_homotopy_map_step R) 2
        (two_cocycle_triangle_resp x)).
    + change (two_cocycle_triangle_value_resp (two_cocycle_triangle_resp x) ≈S x).
      apply two_cocycle_triangle_β.
Qed.

End InverseActions.

(** ** From Coefficient Inverses to Actual Cylinders

    The chosen coefficient functors satisfy action equations, with no
    equality of their preservation records or choice of Kan fillers. *)

(** ** 从系数逆到实际柱

    选定系数函子满足作用方程，不要求保持性记录相等或选择 Kan 填充。 *)

Section CoefficientInverses.
Universes u p.
Context {M N : Monoid} (F : Fct B(M) B(N)) (G : Fct B(N) B(M))
    (L : ∀ x : M, @fmap _ _ G tt tt (@fmap _ _ F tt tt x) ≈S x)
    (R : ∀ x : N, @fmap _ _ F tt tt (@fmap _ _ G tt tt x) ≈S x).
Let a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)
  := CocycleCoefficientN F.
Let b : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M)
  := CocycleCoefficientN G.

(** Keep the map induced by the specified inverse coefficient functor. *)

(** 保留指定逆系数函子诱导的映射。 *)

Definition cocycle_coefficient_inverse_is_iso
  : @is_iso (FctCat (Δ^op) SetCat@{u p _ _}) _ _ a.
Proof.
  exists b. split.
  - change ((b ∘Nv a) ≈N IdN).
    transitivity (CocycleCoefficientN (G ∘F F)).
    + symmetry. apply cocycle_coefficient_comp.
    + transitivity (CocycleCoefficientN (IdF : Fct B(M) B(M))).
      * apply (snd (cocycle_coefficient_eq_iff (G ∘F F) (IdF : Fct B(M) B(M)))). intro x. cbn. destruct (F tt). exact (L x).
      * apply cocycle_coefficient_id.
  - change ((a ∘Nv b) ≈N IdN).
    transitivity (CocycleCoefficientN (F ∘F G)).
    + symmetry. apply cocycle_coefficient_comp.
    + transitivity (CocycleCoefficientN (IdF : Fct B(N) B(N))).
      * apply (snd (cocycle_coefficient_eq_iff (F ∘F G) (IdF : Fct B(N) B(N)))). intro x. cbn. destruct (G tt). exact (R x).
      * apply cocycle_coefficient_id.
Defined.

(** The same selected inverse now carries both actual inverse cylinders. *)

(** 同一选定逆现在带有两份实际逆柱。 *)

Definition cocycle_coefficient_inverse_homotopy_equiv
  : is_cocycle_homotopy_equiv a
  := cocycle_is_iso_homotopy_equiv a cocycle_coefficient_inverse_is_iso.

End CoefficientInverses.
