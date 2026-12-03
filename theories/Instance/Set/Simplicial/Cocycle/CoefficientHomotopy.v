From Cats Require Export
  Instance.Set.Simplicial.Cocycle.Coefficients
  Instance.Set.Simplicial.Cocycle.Homotopy.

(** * Rigidity of Coefficient Maps under Generated Homotopy

    Sphere evaluation detects the coefficient arrow action even after
    finite chains of homotopies, reversals and natural equality changes.
    Conversely, equality of coefficient actions gives natural equality
    and hence a generator. Only coefficient monoids are required. *)

(** * 系数映射在生成同伦下的刚性

    球面求值在有限次同伦、反向及自然相等替换后仍检测系数箭头作用。反之，
    系数作用相等给出自然相等，从而给出生成元。这里只要求系数幺半群。 *)

(** Generated homotopy of coefficient-induced maps is exactly pointwise
    specified equality of their coefficient arrow actions. *)

(** 系数诱导映射的生成同伦恰为其系数箭头作用的逐点指定相等。 *)

Lemma cocycle_coefficient_homotopy_iff@{u p +} {M N : Monoid}
    (F G : Fct B(M) B(N))
  : ((CocycleCoefficientN F :
      CocycleHomotopyMapS (M := N)
        (Z²(M) : Fct (Δ^op) SetCat@{u p _ _})) ≈S
      CocycleCoefficientN G) ↔
    (∀ a : M, @fmap _ _ F tt tt a ≈S @fmap _ _ G tt tt a).
Proof.
  split.
  - intros E a.
    exact (@func_proper _ _
      (cocycle_homotopy_evaluation_resp (M := N)
        (two_cocycle_simplex_unit (M := M) 0)
        (cocycle_two_sphere_resp (M := M) a)) _ _ E).
  - intro E. apply cocycle_homotopy_map_eq.
    exact (snd (cocycle_coefficient_eq_iff F G) E).
Qed.

(** The same family has no additional identifications after passing
    from natural equality to the generated map-homotopy relation. *)

(** 从自然相等转到生成映射同伦关系后，同一映射族没有新增的等同。 *)

Lemma cocycle_coefficient_homotopy_nat_iff@{u p +} {M N : Monoid}
    (F G : Fct B(M) B(N))
  : ((CocycleCoefficientN F :
      CocycleHomotopyMapS (M := N)
        (Z²(M) : Fct (Δ^op) SetCat@{u p _ _})) ≈S
      CocycleCoefficientN G) ↔
    ((CocycleCoefficientN F :
      (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)) ≈N
      CocycleCoefficientN G).
Proof.
  split.
  - intro E. apply (snd (cocycle_coefficient_eq_iff F G)).
    exact (fst (cocycle_coefficient_homotopy_iff F G) E).
  - apply cocycle_homotopy_map_eq.
Qed.
