From Cats Require Export
  Cat.CCC.Presentation.Syntax.
From Cats Require Import
  STLC.Types.Semantics
  Cat.Core
  Cat.Isomorphism
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.Core
  Cat.CCC.Core
  Cat.CCC.Functor.

#[local]
Open Scope ob_scope.
#[local]
Open Scope hom_scope.

(** * Interpreting a Presentation

    Interpret each operation between the objects specified
    by its input and output codes. Soundness needs exactly
    the equations supplied by the presentation. *)

(** * 解释理论呈现

    将每个运算解释为输入与输出编码指定的对象之间的箭头。
    可靠性只需要呈现中给定的方程。 *)

Section Interpretation.
Context {S : Signature} {C : CCC} (v : S → C)
  (op : ∀ X Y : Ty S, primitive X Y → Hom (TyI v X) (TyI v Y)).

Fixpoint expr_interp {X Y : Ty S} (f : Expr X Y)
  : Hom (TyI v X) (TyI v Y)
  := match f with
     | e_prim c => op _ _ c
     | e_var => @Cat.Core.id C _
     | e_sub g h => expr_interp g ∘ expr_interp h
     | e_unit => !
     | e_pair g h => ⟨expr_interp g, expr_interp h⟩
     | e_fst => π1
     | e_snd => π2
     | e_lam g => ƛ (expr_interp g)
     | e_eval => eval
     end.

End Interpretation.

(** The interpretation descends to the generated equations
    by induction on derivations. *)

(** 对推导归纳，可知解释尊重生成的等式。 *)

Section Models.
Context {T : LambdaTheory} {C : CCC} (v : T → C)
  (op : ∀ X Y : Ty T, primitive X Y → Hom (TyI v X) (TyI v Y)).

Definition satisfies_equations
  := ∀ (X Y : Ty T) (f g : Expr X Y),
       @equation T (LambdaTheory_hasEquations T) X Y f g →
       expr_interp v op f ≈ expr_interp v op g.

Context (h : satisfies_equations).

Lemma expr_interp_sound {X Y : Ty T} {f g : Expr X Y}
    (p : ExprEq T f g)
  : expr_interp v op f ≈ expr_interp v op g.
Proof.
  induction p; cbn [e_body e_apply expr_interp].
  - apply h. assumption.
  - reflexivity.
  - symmetry. assumption.
  - etransitivity; eassumption.
  - apply comp_proper; assumption.
  - apply comp_id_l.
  - apply comp_id_r.
  - apply comp_assoc.
  - apply terminal_arrow_unique. exact I.
  - apply product_β1.
  - apply product_β2.
  - apply product_pair_unique. split; assumption.
  - apply exp_β.
  - apply exp_curry_unique. assumption.
Qed.

#[program]
Definition ExprInterpretF
  : Fct (ExprCat T) C
  := MakeFct
    {|fobj := TyI v
    ; fmap _ _ := expr_interp v op
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g p. exact (expr_interp_sound p). Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** The chosen interpretation preserves the CCC operations.
    Its inverse product comparison pairs the two projections. *)

(** 选定解释保持笛卡尔闭结构，其逆积比较是两个投影的配对。 *)

#[program]
Definition ExprInterpretF_IsCCCF
  : @IsCCCF (ExprCCC T) C ExprInterpretF
  :=
  {|IsCCCF_preservesTerminal := {|fct_terminal := terminal_universal|}
  ; IsCCCF_preservesProduct :=
      {|fct_product X Y := product_universal|}
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  refine (is_iso_equiv (f := id) _ iso_refl.2).
  symmetry. unfold fct_exp_cmp, exp_cmp.
  transitivity (ƛ eval[TyI v X,TyI v Y]).
  - apply exp_curry_proper.
    transitivity (eval[TyI v X,TyI v Y] ∘ id).
    + apply comp_proper; [reflexivity |].
      symmetry. apply product_pair_unique.
      split; apply comp_id_r.
    + apply comp_id_r.
  - apply exp_curry_eval.
Defined.

Definition ExprInterpretCCCF
  : CCCFct (ExprCCC T) C
  := CCCFctOfIsCCCF ExprInterpretF ExprInterpretF_IsCCCF.

End Models.
