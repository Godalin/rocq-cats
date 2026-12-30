From Cats Require Export
  CHL.Simple.ProofCategory.
From Cats Require Import
  STLC.TypeCategory
  Cat.Core
  Cat.CatCat
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core
  Cat.CCC.Category
  Cat.Equivalence.CCC.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_ty_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_sub_scope.

(** * Truth, Conjunction and Implication

    Select the universal arrows directly on IPC trees.
    In particular, a transpose discharges an assumption
    after replacing one conjunction by its two factors. *)

(** * 真、合取与蕴含

    直接在 IPC 树上选取泛箭头。转置时先以两个假设替换
    一个合取假设，再解除其中一个假设。 *)

Section Connectives.
Universes b e l.
Context (V : Type@{b}).
Let P := ProofCat V : Cat@{b b e l l}.

#[program]
Definition ProofCat_HasTerminal
  : HasTerminal P
  := {|Term := ty_unit|}.
Next Obligation.
  intro A. exists proof_truth.
  split; [exact I|intros f _; apply proof_eq_truth].
Defined.

#[program]
Definition ProofCat_HasProduct
  : HasProduct P
  := {|Prod := ty_prod
     ; π1 _ _ := proof_fst (proof_id _)
     ; π2 _ _ := proof_snd (proof_id _)
     |}.
Next Obligation.
  intros Z f g. exists (proof_pair f g). split.
  - split.
    + refine (proof_eq_trans _ (proof_eq_and_β1 f g)).
      apply proof_eq_tree. reflexivity.
    + refine (proof_eq_trans _ (proof_eq_and_β2 f g)).
      apply proof_eq_tree. reflexivity.
  - intros h [p q]. eapply proof_eq_trans.
    + apply proof_eq_sym, proof_eq_and_η.
    + apply proof_eq_pair.
      * eapply proof_eq_trans; [|exact p].
        apply proof_eq_tree. reflexivity.
      * eapply proof_eq_trans; [|exact q].
        apply proof_eq_tree. reflexivity.
Defined.

End Connectives.

(** ** Changing Premises

    Split a conjunctive premise before introduction.
    Conversely, apply a weakened function to the newest
    assumption and substitute both projections. *)

(** ** 变换前提

    引入蕴含前拆分合取前提。反向则将弱化后的函数应用于最新
    假设，再代入两个投影。 *)

Section Premises.
Universes b e.
Context {V : Type@{b}} {Z A U : Ty V}.

Definition proof_split (p : SimpleProof (∅ ▻ (Z × A)) U)
  : SimpleProof (∅ ▻ Z ▻ A) U.
Proof.
  refine (proof_subst p _).
  intros T [x|x]; [destruct x|destruct x].
  exact (proof_pair (proof_var (↑v 𝟘)) (proof_var 𝟘)).
Defined.

Definition proof_merge (p : SimpleProof (∅ ▻ Z ▻ A) U)
  : SimpleProof (∅ ▻ (Z × A)) U.
Proof.
  refine (proof_subst p _).
  intros T [[x|x]|x]; destruct x.
  - exact (proof_fst (proof_id _)).
  - exact (proof_snd (proof_id _)).
Defined.

Definition proof_apply (p : SimpleProof (∅ ▻ Z) (A ⇒ U))
  := proof_app (proof_weaken A p) (proof_var 𝟘).

Local Lemma tree_of_decode {Γ B} (p q : @SimpleProof V Γ B)
    (h : decode p = decode q)
  : p.1 = q.1.
Proof.
  rewrite <- (encode_decode p), <- (encode_decode q), h.
  reflexivity.
Qed.

Local Lemma proof_subst_cancel {Γ Δ : Ctx V} {B}
    (p : SimpleProof Γ B)
    (s : ProofSub Δ Γ) (r : ProofSub Γ Δ)
    (h : ∀ T x, ProofEq@{b e}
      (proof_subst (s T x) r) (proof_var x))
  : ProofEq@{b e} (proof_subst (proof_subst p s) r) p.
Proof.
  refine (proof_eq_trans
    (q := proof_subst p (λ T x, proof_subst (s T x) r)) _ _).
  - apply proof_eq_tree, tree_of_decode.
    rewrite !decode_subst, subst_comp. apply subst_ext.
    intros T x. symmetry. apply decode_subst.
  - refine (proof_eq_trans
      (q := proof_subst p (λ _ x, proof_var x)) _ _).
    + apply proof_subst_proper; [apply proof_eq_tree|exact h].
      reflexivity.
    + apply proof_eq_tree, tree_of_decode.
      rewrite decode_subst. apply subst_id.
Qed.

Lemma proof_merge_split (p : SimpleProof (∅ ▻ (Z × A)) U)
  : ProofEq@{b e} (proof_merge (proof_split p)) p.
Proof.
  apply proof_subst_cancel. intros T [x|x]; destruct x.
  refine (proof_eq_trans _ (proof_eq_and_η (proof_id _))).
  apply proof_eq_tree. reflexivity.
Qed.

Lemma proof_split_merge (p : SimpleProof (∅ ▻ Z ▻ A) U)
  : ProofEq@{b e} (proof_split (proof_merge p)) p.
Proof.
  apply proof_subst_cancel. intros T [[x|x]|x]; destruct x.
  - refine (proof_eq_trans _
      (proof_eq_and_β1 (proof_var (↑v 𝟘)) (proof_var 𝟘))).
    apply proof_eq_tree. reflexivity.
  - refine (proof_eq_trans _
      (proof_eq_and_β2 (proof_var (↑v 𝟘)) (proof_var 𝟘))).
    apply proof_eq_tree. reflexivity.
Qed.

Lemma proof_apply_intro (p : SimpleProof (∅ ▻ Z ▻ A) U)
  : ProofEq@{b e} (proof_apply (proof_lam p)) p.
Proof.
  pose (w := @ren_lift V _ _ A (@ren_weaken V (∅ ▻ Z) A)).
  pose (q := proof_subst p (λ T x, proof_var (w T x))).
  refine (proof_eq_trans (q := proof_app (proof_lam q)
    (proof_var 𝟘)) _ _).
  - apply proof_eq_app; [|apply proof_eq_tree; reflexivity].
    apply proof_eq_tree, tree_of_decode.
    rewrite decode_weaken. unfold q.
    change (tm_lam (Renaming.rename (decode p) w) =
      tm_lam (decode (proof_subst p (λ T x, proof_var (w T x))))).
    f_equal. rewrite decode_subst. symmetry. apply subst_ren.
  - refine (proof_eq_trans (proof_eq_imp_β _ _) _).
    apply proof_subst_cancel. intros T [[x|x]|x];
      destruct x; apply proof_eq_tree; reflexivity.
Qed.

End Premises.

(** ** Exponential Universal Property

    Evaluating a candidate after pairing the projections
    amounts to applying it under one more assumption. *)

(** ** 指数泛性质

    将候选箭头与投影配对后求值，等价于在新增假设下应用它。 *)

Section Implication.
Universes b e l.
Context (V : Type@{b}).
Let P := ProofCat V : Cat@{b b e l l}.
#[local]
Instance products : HasProduct P := ProofCat_HasProduct V.

Definition proof_eval_arrow (A U : Ty V)
  : SimpleProof (∅ ▻ ((A ⇒ U) × A)) U
  := proof_app (proof_fst (proof_id _))
       (proof_snd (proof_id _)).

Lemma proof_body {Z A U : Ty V}
    (g : SimpleProof (∅ ▻ Z) (A ⇒ U))
  : @HomEq P (Z × A) U
      (@comp P (Z × A) ((A ⇒ U) × A) U (proof_eval_arrow A U)
        (@cross P products Z A (A ⇒ U) A g (proof_id A)))
      (proof_merge (proof_apply g)).
Proof.
  rewrite cross_η.
  pose (f := proof_cut g (proof_fst (proof_id (Z × A)))).
  pose (a := proof_cut (proof_id A) (proof_snd (proof_id (Z × A)))).
  refine (proof_eq_trans (q := proof_app
    (proof_fst (proof_pair f a)) (proof_snd (proof_pair f a))) _ _).
  - apply proof_eq_tree. reflexivity.
  - refine (proof_eq_trans
      (proof_eq_app (proof_eq_and_β1 f a) (proof_eq_and_β2 f a)) _).
    refine (proof_eq_trans (q := proof_app
      (proof_merge (proof_weaken A g)) a) _ _).
    + apply proof_eq_app; [|apply proof_eq_tree; reflexivity].
      apply proof_eq_tree, tree_of_decode.
      unfold f, proof_merge.
      rewrite decode_cut, decode_subst, decode_weaken, subst_rename.
      apply subst_ext. intros T [x|x]; destruct x; reflexivity.
    + apply proof_eq_tree. reflexivity.
Qed.

#[program]
Definition ProofCat_HasExponential
  : HasExponential products
  := {|exp U A := ty_arr A U; eval := proof_eval_arrow|}.
Next Obligation.
  intros Z f. exists (proof_lam (proof_split f)). split.
  - refine (proof_eq_trans (proof_body _) _).
    refine (proof_eq_trans _ (proof_merge_split f)).
    apply proof_subst_proper; [apply proof_apply_intro|].
    intros. apply proof_eq_tree. reflexivity.
  - intros g h.
    refine (proof_eq_trans (proof_eq_sym (proof_eq_imp_η g)) _).
    apply proof_eq_lam.
    refine (proof_eq_trans (proof_eq_sym (proof_split_merge _)) _).
    apply proof_subst_proper.
    + exact (proof_eq_trans (proof_eq_sym (proof_body g)) h).
    + intros. apply proof_eq_tree. reflexivity.
Defined.

Definition ProofCat_CCC
  : CCC@{b b e l l}
  := MakeCCC P (ProofCat_HasTerminal V) products
       ProofCat_HasExponential.

Definition CurryHowardIso
  : ProofCat_CCC ≅[CCCCat] (TyCat_CCC V : CCC@{b b e l l})
  := EquivalenceCCCIso (ProofCategoryEquivalence V).

End Implication.
