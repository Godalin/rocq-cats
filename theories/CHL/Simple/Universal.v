From Cats Require Export
  CHL.Simple.CurryHoward
  CHL.Simple.Semantics.
From Cats Require Import
  STLC.TypeInterpretation
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Exponential.Core
  Cat.Exponential.Functor
  Cat.Exponential.Transport
  Cat.Isomorphism
  Cat.Morphism
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.

(** * The Universal Map out of Natural Deduction

    Evaluate an IPC derivation in the identity environment.
    This constructs the map directly on proofs. Use the
    substitution and soundness lemmas for its functor laws. *)

(** * 从自然演绎出发的泛映射

    在恒等环境中解释 IPC 推导，直接在证明上构造映射。
    函子律使用代换引理和可靠性。 *)

Section Interpretation.
Universes b e l.
Context {B : Type@{b}} {C : CCC} (v : B → C).
Let P := ProofCat_CCC B : CCC@{b b e l l}.

Definition proof_map {A U : Ty B}
    (p : SimpleProof (∅ ▻ A) U)
  : Hom (TyI v A) (TyI v U)
  := proof_eval v p.2 _ (single_env v A).

#[program]
Definition ProofInterpretF
  : Fct P C
  := MakeFct
    {|fobj := TyI v
    ; fmap _ _ := proof_map
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g h. unfold proof_map.
  rewrite !proof_eval_decode. apply tm_eval_sound.
  exact (decode_eq h).
Qed.
Next Obligation. reflexivity. Qed.
Next Obligation.
  change (proof_map (proof_cut f g) ≈ proof_map f ∘ proof_map g).
  unfold proof_map. rewrite !proof_eval_decode.
  change (tm_eval v (decode (proof_cut f g)) (single_env v X)
    ≈ tm_eval v (decode f) (single_env v Y) ∘
      tm_eval v (decode g) (single_env v X)).
  rewrite decode_cut, tm_eval_subst.
  etransitivity; [|apply tm_eval_comp].
  apply tm_eval_ext. intros W [x|x]; destruct x.
  symmetry. apply comp_id_l.
Qed.

#[program]
Definition ProofInterpretF_IsCCCF
  : @IsCCCF P C ProofInterpretF
  :=
  {|IsCCCF_preservesTerminal :=
      {|fct_terminal := terminal_universal|}
  ; IsCCCF_preservesProduct := {|fct_product X Y := _|}
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  refine (product_cone_equiv _ _ (@product_universal C
    (CartCat_hasProduct C) (TyI v X) (TyI v Y))).
  - symmetry. apply comp_id_r.
  - symmetry. apply comp_id_r.
Defined.
Next Obligation.
  refine (is_iso_equiv (f := id) _ iso_refl.2).
  symmetry. unfold fct_exp_cmp, exp_cmp.
  etransitivity; [|apply exp_curry_eval].
  apply exp_curry_proper.
  etransitivity; [|apply comp_id_r].
  apply comp_proper.
  - change (Exponential.Core.app (π1 (C := C)
      (X := (TyI v Y ^ TyI v X)%ob) (Y := TyI v X) ∘ id) (π2 ∘ id)
      ≈ eval[TyI v X,TyI v Y]).
    rewrite !comp_id_r. unfold Exponential.Core.app.
    etransitivity; [|apply comp_id_r].
    apply comp_proper; [reflexivity|].
    symmetry. apply product_pair_unique. split; apply comp_id_r.
  - symmetry. unfold preserved_product_inv.
    match goal with
    | |- _ ≈ (?w).1 => apply (that w.2)
    end.
    split; rewrite comp_id_r; apply comp_id_r.
Defined.

End Interpretation.

(** ** Lifting a Proof Assignment

    With one conjunctive premise, old assumptions factor
    through the first projection. The new one is the second.
    Splitting the premise cancels both projections. *)

(** ** 提升证明赋值

    在单个合取前提下，旧假设经第一投影分解，新假设由第二
    投影给出。拆分前提后两个投影均可消去。 *)

Section Lifting.
Universes b e.
Context {B : Type@{b}} {Γ : Ctx B} {Z A : Ty B}
  (s : ProofSub (∅ ▻ Z) Γ).

Definition proof_lift
  : ProofSub (∅ ▻ ty_prod Z A) (Γ ▻ A).
Proof.
  intros U [x|x].
  - exact (proof_cut (s U x) (proof_fst (proof_id _))).
  - destruct x. exact (proof_snd (proof_id _)).
Defined.

Lemma proof_lift_intro {U} (p : SimpleProof (Γ ▻ A) U)
  : ProofEq@{b e} (proof_subst (proof_lam p) s)
      (proof_lam (proof_split (proof_subst p proof_lift))).
Proof.
  apply reflect_eq. rewrite decode_subst.
  change (TmEq (tm_lam (subst (decode p) (sub_lift (decode_sub s))))
    (tm_lam (decode (proof_split (proof_subst p proof_lift))))).
  apply tm_eq_lam. unfold proof_split.
  rewrite !decode_subst, subst_comp.
  apply subst_tm_ext. intros T [x|x].
  - unfold sub_comp, decode_sub, proof_lift. cbn [sub_lift].
    rewrite decode_cut, subst_comp.
    rewrite <- subst_ren. apply subst_tm_ext.
    intros W [w|w]; destruct w.
    apply tm_eq_sym, tm_eq_product_β1.
  - destruct x. apply tm_eq_sym, tm_eq_product_β2.
Qed.

End Lifting.

(** ** Uniqueness on Proofs

    Compare a candidate CCC functor with rule evaluation.
    The induction allows a change of source so it extends
    under implication introduction. *)

(** ** 证明上的唯一性

    比较任一候选笛卡尔闭函子与逐规则求值。归纳时允许
    变换源对象，以便在蕴含引入时扩充环境。 *)

Section Comparison.
Universes b e l.
Context {B : Type@{b}} {C : CCC}.
Let P := ProofCat_CCC B : CCC@{b b e l l}.
Context (F : CCCFct P C) (v : B → C)
    (β : ∀ b, v b ≅ F (ty_base b)).

Fixpoint proof_compare (A : Ty B)
  : TyI v A ≅ F A
  := match A as A return TyI v A ≅ F A with
     | ty_base b => β b
     | ty_unit =>
         terminal_unique terminal_universal (fct_terminal (F := F))
     | ty_prod X Y =>
         iso_trans (product_iso (proof_compare X) (proof_compare Y))
           (iso_symm (fct_product_iso F X Y))
     | ty_arr X Y =>
         iso_trans (exp_iso (proof_compare X) (proof_compare Y))
           (iso_symm (fct_exp_cmp F X Y; fct_exp (F := F) X Y))
     end.

Lemma proof_compare_product (X Y : Ty B)
  : (proof_compare (ty_prod X Y)).1
    ≈ fct_product_inv F X Y ∘
      ((proof_compare X).1 × (proof_compare Y).1).
Proof. reflexivity. Qed.

Lemma proof_compare_function (X Y : Ty B)
  : fct_exp_cmp F X Y ∘ (proof_compare (ty_arr X Y)).1
    ≈ (exp_iso (proof_compare X) (proof_compare Y)).1.
Proof.
  change (fct_exp_cmp F X Y ∘
    ((fct_exp (F := F) X Y).1 ∘
      (exp_iso (proof_compare X) (proof_compare Y)).1)
    ≈ (exp_iso (proof_compare X) (proof_compare Y)).1).
  rewrite <- comp_assoc, (snd (fct_exp (F := F) X Y).2).
  apply comp_id_l.
Qed.

Local Definition compares {Z : Ty B} {X : C}
    (z : Hom X (F Z)) {U : Ty B}
    (p : Hom[P] Z U) (a : Hom X (TyI v U))
  := (proof_compare U).1 ∘ a ≈ fmap F p ∘ z.

Local Lemma compare_pair {Z : Ty B} {X : C}
    (z : Hom X (F Z)) {A U : Ty B}
    (p : Hom[P] Z A) (q : Hom[P] Z U)
    (a : Hom X (TyI v A)) (u : Hom X (TyI v U))
    (h : compares z p a) (k : compares z q u)
  : compares z (U := ty_prod A U) (Product.Core.pair p q)
      (Product.Core.pair a u).
Proof.
  unfold compares in *.
  etransitivity; [|apply comp_proper;
    [symmetry; exact (fct_pair F p q)|reflexivity]].
  rewrite proof_compare_product.
  etransitivity; [apply comp_assoc|].
  etransitivity; [|symmetry; apply comp_assoc].
  apply comp_proper; [reflexivity|].
  etransitivity; [apply product_comp_l|].
  etransitivity; [|symmetry; apply product_comp_r].
  apply product_pair_proper; assumption.
Qed.

Local Lemma compare_curry {Z A U : Ty B} {X : C}
    (z : Hom X (F Z)) (p : Hom[P] (ty_prod Z A) U)
    (a : Hom (X × TyI v A) (TyI v U))
    (h : compares
      (fct_product_inv F Z A ∘ (z × (proof_compare A).1)) p a)
  : compares z (U := ty_arr A U)
      (@Exponential.Core.curry P _ _ A U Z p) (ƛ a).
Proof.
  unfold compares in *.
  apply (iso_mono (fct_exp_cmp F A U) (fct_exp (F := F) A U)).
  etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [|apply comp_assoc].
  etransitivity; [apply comp_proper;
    [apply proof_compare_function|reflexivity]|].
  etransitivity; [|apply comp_proper;
    [symmetry; exact (fct_curry F (X := A) (Y := U) (Z := Z) p)
    |reflexivity]].
  change (((proof_compare U).1 ^ (proof_compare A).2.1)%hom
    ∘ (ƛ a) ≈ ƛ (fmap F p ∘ fct_product_inv F Z A) ∘ z).
  rewrite <- exp_curry_dimap, <- exp_curry_comp_r.
  apply exp_curry_proper.
  rewrite h, !comp_assoc, <- cross_comp,
    comp_id_r, (snd (proof_compare A).2.2). reflexivity.
Qed.

Local Lemma compare_comp {Z A U : Ty B} {X : C}
    {z : Hom X (F Z)}
    {f : Hom[P] A U} {a : Hom (TyI v A) (TyI v U)}
    {p : Hom[P] Z A} {x : Hom X (TyI v A)}
    (h : compares (proof_compare A).1 f a)
    (k : compares z p x)
  : compares z (f ∘ p) (a ∘ x).
Proof.
  unfold compares in *.
  rewrite <- comp_assoc, h, comp_assoc, k, <- comp_assoc.
  apply comp_proper; [symmetry; exact (fmap_comp f p)|reflexivity].
Qed.

Local Lemma compare_left (A U : Ty B)
  : compares (proof_compare (ty_prod A U)).1 (U := A)
      (@π1 P _ A U) π1.
Proof.
  unfold compares. rewrite proof_compare_product.
  symmetry. etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [apply comp_proper;
    [exact (fst (fct_product_inv_β F A U))|reflexivity]|].
  rewrite cross_η. apply product_β1.
Qed.

Local Lemma compare_right (A U : Ty B)
  : compares (proof_compare (ty_prod A U)).1 (U := U)
      (@π2 P _ A U) π2.
Proof.
  unfold compares. rewrite proof_compare_product.
  symmetry. etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [apply comp_proper;
    [exact (snd (fct_product_inv_β F A U))|reflexivity]|].
  rewrite cross_η. apply product_β2.
Qed.

Local Lemma compare_eval (A U : Ty B)
  : compares (proof_compare (ty_prod (ty_arr A U) A)).1
      (U := U) (@Exponential.Core.eval P _ _ A U)
      eval[TyI v A,TyI v U].
Proof.
  unfold compares. rewrite proof_compare_product.
  symmetry. etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [apply comp_proper;
    [symmetry; exact (fct_eval F A U)|reflexivity]|].
  etransitivity; [apply comp_assoc|].
  etransitivity; [|apply (exp_iso_eval
    (proof_compare A) (proof_compare U))].
  apply comp_proper; [reflexivity|].
  etransitivity; [symmetry; apply cross_comp|].
  apply cross_proper; [apply proof_compare_function|apply comp_id_l].
Qed.

Local Lemma compare_lift {Z A : Ty B} {X : C} {Γ}
    (s : ProofSub (∅ ▻ Z) Γ) (ρ : Env v X Γ)
    (z : Hom X (F Z))
    (h : ∀ U x, compares z (s U x) (ρ U x))
  : ∀ U x, compares
      (fct_product_inv F Z A ∘ (z × (proof_compare A).1))
      (proof_lift s U x) (env_lift v ρ U x).
Proof.
  intros U [x|x].
  - change ((proof_compare U).1 ∘ (ρ U x ∘ π1) ≈
      fmap F ((s U x : Hom[P] Z U) ∘ π1) ∘
      (fct_product_inv F Z A ∘ (z × (proof_compare A).1))).
    unfold compares in h. rewrite <- comp_assoc, h, fmap_comp.
    rewrite !comp_assoc, <- (comp_assoc (fmap F π1)),
      (fst (fct_product_inv_β F Z A)), cross_η, product_β1.
    reflexivity.
  - destruct x. unfold compares.
    symmetry. etransitivity; [symmetry; apply comp_assoc|].
    etransitivity; [apply comp_proper;
      [exact (snd (fct_product_inv_β F Z A))|reflexivity]|].
    rewrite cross_η. apply product_β2.
Qed.

Local Lemma compare_proof {Γ A} {p : Tree Γ A} (h : InFragment p)
  : ∀ (Z : Ty B) (X : C) (s : ProofSub (∅ ▻ Z) Γ)
      (ρ : Env v X Γ) (z : Hom X (F Z)),
    (∀ U x, compares z (s U x) (ρ U x)) →
    compares z (U := A) (proof_subst (p; h) s) (proof_eval v h X ρ).
Proof.
  induction h; intros Z X s ρ z k.
  - unfold compares. etransitivity; [exact (k _ x)|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, proof_eq_tree. symmetry. apply proof_env_var.
  - apply terminal_arrow_eq. exact (fct_terminal (F := F)).
  - pose proof (compare_pair z _ _ _ _
      (IHh1 Z X s ρ z k) (IHh2 Z X s ρ z k)) as e.
    unfold compares in *. etransitivity; [exact e|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, proof_eq_tree. reflexivity.
  - pose proof (compare_comp (compare_left _ _)
      (IHh Z X s ρ z k)) as e.
    unfold compares in *. etransitivity; [exact e|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, proof_eq_tree. reflexivity.
  - pose proof (compare_comp (compare_right _ _)
      (IHh Z X s ρ z k)) as e.
    unfold compares in *. etransitivity; [exact e|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, proof_eq_tree. reflexivity.
  - pose proof (IHh _ _ _ _ _ (compare_lift s ρ z k)) as e.
    pose proof (compare_curry z _ _ e) as a.
    unfold compares in *. etransitivity; [exact a|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, proof_eq_sym.
    exact (proof_lift_intro s (p; h)).
  - pose proof (compare_pair z _ _ _ _
      (IHh1 Z X s ρ z k) (IHh2 Z X s ρ z k)) as e.
    pose proof (compare_comp (compare_eval _ _) e) as a.
    unfold compares in *. etransitivity; [exact a|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper.
    refine (proof_eq_trans (q := proof_app
      (proof_fst (proof_pair (proof_subst (p; h1) s)
        (proof_subst (q; h2) s)))
      (proof_snd (proof_pair (proof_subst (p; h1) s)
        (proof_subst (q; h2) s)))) _ _).
    + apply proof_eq_tree. reflexivity.
    + refine (proof_eq_trans
        (proof_eq_app (proof_eq_and_β1 _ _)
          (proof_eq_and_β2 _ _)) _).
      apply proof_eq_tree. reflexivity.
Qed.

Lemma proof_compare_natural {A U : Ty B}
    (p : SimpleProof (∅ ▻ A) U)
  : (proof_compare U).1 ∘ proof_map v p
    ≈ fmap F p ∘ (proof_compare A).1.
Proof.
  pose (s := (λ T x, proof_var x) : ProofSub (∅ ▻ A) (∅ ▻ A)).
  assert (h : ∀ T x, compares (proof_compare A).1 (s T x)
    (single_env v A T x)).
  { intros T [x|x]; destruct x.
    change ((proof_compare A).1 ∘ id
      ≈ fmap F (@Cat.Core.id P A) ∘ (proof_compare A).1).
    rewrite fmap_id, comp_id_l, comp_id_r. reflexivity. }
  etransitivity; [exact (compare_proof p.2 _ _ _ _ _ h)|].
  apply comp_proper; [|reflexivity].
  apply fmap_proper, proof_eq_tree.
  rewrite <- (encode_decode (proof_subst _ s)), decode_subst.
  change (deriv_of_tm (subst (decode p) sub_id) = p.1).
  rewrite subst_id. exact (encode_decode p).
Qed.

Definition ProofComparisonIso
  : (ProofInterpretF v : Fct P C) ≅N F.
Proof.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ X, (proof_compare X).1).
  - intros X Y f. exact (proof_compare_natural f).
  - exact (λ X, (proof_compare X).2).
Defined.

End Comparison.

(** ** Initiality with Fixed Atoms

    Evaluation supplies the universal arrow. The comparison
    above extends the prescribed isomorphisms on the atoms.
    This argument needs no initiality theorem for terms. *)

(** ** 固定原子时的始性

    求值给出泛箭头，以上比较扩张指定的原子同构。
    该论证无须项模型的始性定理。 *)

Section Universal.
Universes b e l.
Context (B : Type@{b}).
Let P := ProofCat_CCC B : CCC@{b b e l l}.

Definition ProofModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel P (Build_HasGenInterp B P ty_base).

Definition ProofModelMap (M : CCCModel@{b l b b e} B)
  : Hom[CCCModelCat B] ProofModel M.
Proof.
  pose (F := CCCFctOfIsCCCF (C := P) (D := M)
    (ProofInterpretF (gen M)) (ProofInterpretF_IsCCCF (gen M))).
  exact (CCCModelMapOfIso (X := ProofModel) (Y := M)
    F (λ _, iso_refl)).
Defined.

Definition ProofModel_initial
  : @is_initial (CCCModelCat B) ProofModel.
Proof.
  intro M. exists (ProofModelMap M). split; [exact I|].
  intros F _. change (CCCModelMapEq F (ProofModelMap M)).
  symmetry.
  exists (ProofComparisonIso (C := M) F (gen M) (gen_iso F)).
  intro x. apply comp_id_r.
Defined.

End Universal.

Arguments ProofModelMap {_} _.
