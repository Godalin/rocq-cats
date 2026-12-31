From Cats Require Export
  Cat.CCC.Presentation.Interpretation.
From Cats Require Import
  STLC.Types.Semantics
  Cat.Core
  Cat.Isomorphism
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Morphism
  Cat.Natural
  Cat.Product.Transport
  Cat.Exponential.Functor
  Cat.Exponential.Transport.

#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.

(** * Comparing an Interpretation and a Weak Translation

    A comparison on the generators extends to all type codes.
    For an arrow type, transport its domain contravariantly
    before inverting the canonical exponential comparison. *)

(** * 比较解释与弱翻译

    生成元处的比较扩张到全部类型编码。在箭头类型处，
    先逆变地搬运定义域，再应用规范指数比较的逆。 *)

Section Comparison.
Context {T : LambdaTheory} {C : CCC}
    (F : CCCFct (ExprCCC T) C)
    (v : T → C) (β : ∀ b, v b ≅ F (ty_base b)).

Let E := ExprCCC T.

Fixpoint expr_compare (A : Ty T)
  : TyI v A ≅ F A
  := match A as A return TyI v A ≅ F A with
     | ty_base b => β b
     | ty_unit =>
         terminal_unique terminal_universal (fct_terminal (F := F))
     | ty_prod X Y =>
         iso_trans (product_iso (expr_compare X) (expr_compare Y))
           (iso_symm (fct_product_iso F X Y))
     | ty_arr X Y =>
         iso_trans (exp_iso (expr_compare X) (expr_compare Y))
           (iso_symm (fct_exp_cmp F X Y; fct_exp (F := F) X Y))
     end.

Lemma expr_compare_product (X Y : Ty T)
  : (expr_compare (ty_prod X Y)).1
    ≈ fct_product_inv F X Y ∘
      ((expr_compare X).1 × (expr_compare Y).1).
Proof. reflexivity. Qed.

Lemma expr_compare_function (X Y : Ty T)
  : fct_exp_cmp F X Y ∘ (expr_compare (ty_arr X Y)).1
    ≈ (exp_iso (expr_compare X) (expr_compare Y)).1.
Proof.
  change (fct_exp_cmp F X Y ∘
    ((fct_exp (F := F) X Y).1 ∘
      (exp_iso (expr_compare X) (expr_compare Y)).1)
    ≈ (exp_iso (expr_compare X) (expr_compare Y)).1).
  rewrite <- comp_assoc, (snd (fct_exp (F := F) X Y).2).
  apply comp_id_l.
Qed.

(** It suffices to check naturality on primitive rules. *)

(** 自然性只需在原始规则上检验。 *)

Context (op : ∀ X Y : Ty T,
    primitive X Y → Hom (TyI v X) (TyI v Y))
    (rule : ∀ X Y (c : primitive X Y),
      (expr_compare Y).1 ∘ op X Y c
      ≈ fmap F (e_prim c) ∘ (expr_compare X).1).

Lemma expr_compare_natural {X Y : Ty T} (f : Expr X Y)
  : (expr_compare Y).1 ∘ expr_interp v op f
    ≈ fmap F f ∘ (expr_compare X).1.
Proof.
  induction f; cbn [expr_interp].
  - apply rule.
  - rewrite comp_id_r. symmetry.
    etransitivity; [|apply comp_id_l].
    apply comp_proper; [apply (@fmap_id E C _ _ (isFct F)) |].
    reflexivity.
  - rewrite <- comp_assoc, IHf1, comp_assoc, IHf2.
    rewrite <- !comp_assoc. apply comp_proper; [|reflexivity].
    symmetry. exact (@fmap_comp E C _ _ (isFct F) X Y Z f1 f2).
  - apply terminal_arrow_eq. exact (fct_terminal (F := F)).
  - etransitivity; [|apply comp_proper;
      [symmetry; exact (fct_pair F (X := Y) (Y := Z) (Z := X)
        f1 f2) | reflexivity]].
    rewrite expr_compare_product, !comp_assoc.
    apply comp_proper; [reflexivity |].
    etransitivity; [apply product_comp_l |].
    etransitivity; [|symmetry; apply product_comp_r].
    apply product_pair_proper; assumption.
  - rewrite expr_compare_product, <- comp_assoc.
    symmetry. etransitivity.
    + apply comp_proper; [exact (fst (fct_product_inv_β F X Y)) |].
      reflexivity.
    + rewrite cross_η. apply product_β1.
  - rewrite expr_compare_product, <- comp_assoc.
    symmetry. etransitivity.
    + apply comp_proper; [exact (snd (fct_product_inv_β F X Y)) |].
      reflexivity.
    + rewrite cross_η. apply product_β2.
  - change (e_lam f) with (@curry (ExprCCC T) _ _ Y Z X f).
    apply (iso_mono (fct_exp_cmp F Y Z) (fct_exp (F := F) Y Z)).
    rewrite <- !comp_assoc, expr_compare_function, fct_curry.
    change (((expr_compare Z).1 ^ (expr_compare Y).2.1)%hom
      ∘ (ƛ (expr_interp v op f))
      ≈ ƛ (fmap F f ∘ fct_product_inv F X Y) ∘ (expr_compare X).1).
    rewrite <- exp_curry_dimap, <- exp_curry_comp_r.
    apply exp_curry_proper.
    rewrite IHf, expr_compare_product, !comp_assoc, <- cross_comp,
      comp_id_r, (snd (expr_compare Y).2.2). reflexivity.
  - rewrite expr_compare_product, <- comp_assoc. symmetry.
    etransitivity.
    + apply comp_proper; [symmetry; exact (fct_eval F X Y) |].
      reflexivity.
    + rewrite comp_assoc. etransitivity;
        [|exact (exp_iso_eval (expr_compare X) (expr_compare Y))].
      apply comp_proper; [reflexivity |].
      etransitivity; [symmetry; apply cross_comp |].
      apply cross_proper; [apply expr_compare_function |].
      apply comp_id_l.
Qed.

Definition ExprComparisonIso (h : satisfies_equations (T := T) v op)
  : ExprInterpretF v op h ≅N F.
Proof.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ X, (expr_compare X).1).
  - intros X Y f. exact (expr_compare_natural f).
  - exact (λ X, (expr_compare X).2).
Defined.

End Comparison.
