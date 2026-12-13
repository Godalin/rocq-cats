From Cats Require Export
  Instance.Bool.CocycleSphere
  Instance.Set.Simplicial.Cocycle.Coefficients
  Instance.Set.Simplicial.Cocycle.Homotopy.

(** * A Collapsing Boolean Coefficient Map

    The unit-valued monoid map induces an actual simplicial endomorphism.
    Its nonzero sphere coefficient distinguishes it from the identity
    even under finite chains of homotopies, reversals and natural equality. *)

(** * 塌缩的 Boolean 系数映射

    取单位值的幺半群映射诱导实际的单纯自映射。非零球面系数使它与恒等映射
    不同，即使允许有限次同伦、反向及自然相等也不等同。 *)

(** The arrow map is constantly the multiplicative unit, false. *)

(** 箭头映射恒取乘法单位 false。 *)

Program Definition BoolCollapseF : Fct B(BoolS_Monoid) B(BoolS_Monoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ _ := false
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Induce the actual coefficient-collapse map in all simplex degrees. *)

(** 在全部单形维度中诱导实际系数塌缩映射。 *)

Definition BoolCocycleCollapseN : BoolCocycleModel ⇒ BoolCocycleModel
  := CocycleCoefficientN BoolCollapseF.

(** The identity and collapse have distinct coefficients on the existing
    nonzero based sphere, hence distinct generated homotopy classes. *)

(** 恒等与塌缩在已有非零基点球面上的系数不同，因此生成同伦类不同。 *)

Lemma bool_cocycle_identity_not_collapse
  : ¬ ((IdN : CocycleHomotopyMapS BoolCocycleModel) ≈S BoolCocycleCollapseN).
Proof.
  intro H.
  pose proof (@func_proper _ _
    (cocycle_homotopy_evaluation_resp (M := BoolS_Monoid)
      (two_cocycle_simplex_unit 0) bool_cocycle_sphere) _ _ H) as E.
  change (true = false) in E. discriminate E.
Qed.
