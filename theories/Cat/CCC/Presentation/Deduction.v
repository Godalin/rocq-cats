From Cats Require Export
  Cat.CCC.Presentation.Syntax.
From Cats Require Import
  Cat.Core
  Cat.Induced
  Cat.Isomorphism
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Natural
  Cat.CatCat
  Cat.Equivalence.CCC
  Cat.CCC.Category.

#[local]
Open Scope hom_scope.
#[local]
Open Scope stlc_ty_scope.

(** * Deductions with Primitive Rules

    A sequent has one premise, which may be a conjunction.
    Cut is explicit. Unlike the combinator syntax, elimination
    rules take the deductions to which they apply. *)

(** * 带原始规则的推导

    相继式只有一个前提，前提可以是合取。切规则显式出现。
    与组合子语法不同，消去规则直接接受所作用的推导。 *)

Inductive Deduction {S : Signature} : Ty S → Ty S → Type :=
  | d_rule {X Y} : primitive X Y → Deduction X Y
  | d_ax {X} : Deduction X X
  | d_cut {X Y Z} : Deduction Y Z → Deduction X Y → Deduction X Z
  | d_true {X} : Deduction X ⊤
  | d_and {X Y Z} :
      Deduction X Y → Deduction X Z → Deduction X (Y × Z)
  | d_left {X Y Z} : Deduction X (Y × Z) → Deduction X Y
  | d_right {X Y Z} : Deduction X (Y × Z) → Deduction X Z
  | d_intro {X Y Z} : Deduction (X × Y) Z → Deduction X (Y ⇒ Z)
  | d_elim {X Y Z} :
      Deduction X (Y ⇒ Z) → Deduction X Y → Deduction X Z.

Arguments d_rule {_ _ _} _.
Arguments d_ax {_ _}.
Arguments d_cut {_ _ _ _} _ _.
Arguments d_true {_ _}.
Arguments d_and {_ _ _ _} _ _.
Arguments d_left {_ _ _ _} _.
Arguments d_right {_ _ _ _} _.
Arguments d_intro {_ _ _ _} _.
Arguments d_elim {_ _ _ _} _ _.

Fixpoint proof_expr {S : Signature} {X Y : Ty S}
    (p : Deduction X Y)
  : Expr X Y
  := match p with
     | d_rule c => e_prim c
     | d_ax => e_var
     | d_cut q r => e_sub (proof_expr q) (proof_expr r)
     | d_true => e_unit
     | d_and q r => e_pair (proof_expr q) (proof_expr r)
     | d_left q => e_sub e_fst (proof_expr q)
     | d_right q => e_sub e_snd (proof_expr q)
     | d_intro q => e_lam (proof_expr q)
     | d_elim q r => e_apply (proof_expr q) (proof_expr r)
     end.

Fixpoint expr_proof {S : Signature} {X Y : Ty S}
    (f : Expr X Y)
  : Deduction X Y
  := match f with
     | e_prim c => d_rule c
     | e_var => d_ax
     | e_sub g h => d_cut (expr_proof g) (expr_proof h)
     | e_unit => d_true
     | e_pair g h => d_and (expr_proof g) (expr_proof h)
     | e_fst => d_left d_ax
     | e_snd => d_right d_ax
     | e_lam g => d_intro (expr_proof g)
     | e_eval => d_elim (d_left d_ax) (d_right d_ax)
     end.

(** The readback of evaluation applies the two projections
    to the same assumption. Their pairing is the identity. *)

(** 求值读回为在同一假设下对两个投影作蕴含消去。
    两个投影的配对为恒等。 *)

Lemma proof_expr_roundtrip (T : LambdaTheory)
    {X Y : Ty T} (f : Expr X Y)
  : ExprEq T (proof_expr (expr_proof f)) f.
Proof.
  induction f; cbn.
  - apply ee_refl.
  - apply ee_refl.
  - apply ee_sub; assumption.
  - apply ee_refl.
  - apply ee_pair.
    + eapply ee_trans; [apply ee_fst | assumption].
    + eapply ee_trans; [apply ee_snd | assumption].
  - apply ee_id_r.
  - apply ee_id_r.
  - apply ee_lam. eapply ee_trans; [apply ee_beta | assumption].
  - unfold e_apply. eapply ee_trans; [|apply ee_id_r].
    apply ee_sub; [apply ee_refl |].
    apply ee_sym. apply ee_pair; apply ee_refl.
Qed.

Minks.Mixin HasProofEquations (S : Signature)
  :=
  { proof_equation : ∀ {X Y : Ty S},
      Deduction X Y → Deduction X Y → Type }.

Minks.Struct DeductiveSystem
  over  signature : Signature
  with  hasProofEquations : HasProofEquations.

(** ** Transporting Axiom Schemes

    Take the direct image of the specified equations. No
    conversion or equality on the generators is assumed. *)

(** ** 搬运公理族

    取指定等式的直接像，不在生成元上预设转换或相等。 *)

Inductive TermAxiom (D : DeductiveSystem) {X Y : Ty D}
    : Expr X Y → Expr X Y → Type :=
  | term_axiom (p q : Deduction X Y) :
      @proof_equation D (DeductiveSystem_hasProofEquations D)
        X Y p q → TermAxiom D (proof_expr p) (proof_expr q).

Inductive ProofAxiom (T : LambdaTheory) {X Y : Ty T}
    : Deduction X Y → Deduction X Y → Type :=
  | proof_axiom (f g : Expr X Y) :
      @equation T (LambdaTheory_hasEquations T) X Y f g →
      ProofAxiom T (expr_proof f) (expr_proof g).

Definition LambdaOf (D : DeductiveSystem)
  : LambdaTheory
  := MakeLambdaTheory D {|equation X Y := @TermAxiom D X Y|}.

Definition DeductionOf (T : LambdaTheory)
  : DeductiveSystem
  := MakeDeductiveSystem T
    {|proof_equation X Y := @ProofAxiom T X Y|}.

(** Elimination is a definitional extension by projection
    and application. Compare deductions after expanding these
    two rules using only the translated generating axioms. *)

(** 消去规则是由投影和应用给出的定义性扩张。
    展开这两条规则后，仅用翻译所得的生成公理来比较推导。 *)

Definition InducedDeductionEq (D : DeductiveSystem) {X Y : Ty D}
    (p q : Deduction X Y)
  := ExprEq (LambdaOf D) (proof_expr p) (proof_expr q).

Lemma expr_proof_roundtrip (D : DeductiveSystem)
    {X Y : Ty D} (p : Deduction X Y)
  : InducedDeductionEq D (expr_proof (proof_expr p)) p.
Proof. apply (proof_expr_roundtrip (LambdaOf D)). Qed.

(** ** A Change of Generating Equations

    A map of axioms into consequences extends to all
    derivations, even when the two presentations have
    different primitive equations. *)

(** ** 更换生成等式

    若一组公理均可从另一组公理推出，则这一蕴含可扩展到全部推导。 *)

Lemma expr_eq_extend {S : Signature} (P Q : HasEquations S)
    (k : ∀ X Y (f g : @Expr S X Y), @equation S P X Y f g →
      ExprEq (MakeLambdaTheory S Q) f g)
    {X Y : Ty S} {f g : Expr X Y}
    (h : ExprEq (MakeLambdaTheory S P) f g)
  : ExprEq (MakeLambdaTheory S Q) f g.
Proof.
  induction h.
  - apply k. assumption.
  - apply (ee_refl (MakeLambdaTheory S Q)).
  - apply (ee_sym (MakeLambdaTheory S Q)). assumption.
  - eapply (ee_trans (MakeLambdaTheory S Q)); eassumption.
  - apply (ee_sub (MakeLambdaTheory S Q)); assumption.
  - apply (ee_id_l (MakeLambdaTheory S Q)).
  - apply (ee_id_r (MakeLambdaTheory S Q)).
  - apply (ee_assoc (MakeLambdaTheory S Q)).
  - apply (ee_terminal (MakeLambdaTheory S Q)).
  - apply (ee_fst (MakeLambdaTheory S Q)).
  - apply (ee_snd (MakeLambdaTheory S Q)).
  - apply (ee_pair (MakeLambdaTheory S Q)); assumption.
  - apply (ee_beta (MakeLambdaTheory S Q)).
  - apply (ee_lam (MakeLambdaTheory S Q)). assumption.
Qed.

Lemma term_axioms_roundtrip (T : LambdaTheory)
    {X Y : Ty T} (f g : Expr X Y)
  : ExprEq (LambdaOf (DeductionOf T)) f g ↔ ExprEq T f g.
Proof.
  split.
  - apply (expr_eq_extend
      (LambdaTheory_hasEquations (LambdaOf (DeductionOf T)))
      (LambdaTheory_hasEquations T)).
    intros A B u v h. destruct h as [p q h]. destruct h.
    eapply ee_trans; [apply proof_expr_roundtrip |].
    eapply ee_trans; [apply ee_given; eassumption |].
    apply ee_sym. apply proof_expr_roundtrip.
  - apply (expr_eq_extend (LambdaTheory_hasEquations T)
      (LambdaTheory_hasEquations (LambdaOf (DeductionOf T)))).
    intros A B u v h.
    pose (r := @proof_expr_roundtrip (LambdaOf (DeductionOf T))).
    eapply ee_trans; [apply ee_sym; apply r |].
    eapply ee_trans; [|apply r].
    apply ee_given. apply term_axiom.
    apply (proof_axiom T). exact h.
Qed.

(** ** The Category of Deductions

    Its arrows are actual proof trees and composition is cut.
    A theory with exactly the same consequences supplies an
    equivalent category of combinators. *)

(** ** 推导范畴

    箭头是证明树，复合是切规则。若项理论具有恰好相同的等式后承，
    就得到与之等价的组合子范畴。 *)

Section Proofs.
Context (D : DeductiveSystem).

#[program]
Definition DeductionS (X Y : Ty D)
  : SetC
  := MakeSetC (Deduction X Y) {|set_equiv := @InducedDeductionEq D X Y|}.
Next Obligation.
  split; unfold InducedDeductionEq.
  - intro p. apply ee_refl.
  - intros p q. apply ee_sym.
  - intros p q r. apply ee_trans.
Qed.

#[program]
Definition DeductionCat
  : Cat
  := MakeCat (Ty D)
    {|CatHomSet := DeductionS
    ; cat_id _ := d_ax
    ; cat_comp _ _ _ := d_cut
    |}.
Next Obligation.
  intros f g h u v k. exact (ee_sub (LambdaOf D) h k).
Qed.
Next Obligation. apply (ee_id_r (LambdaOf D)). Qed.
Next Obligation. apply (ee_id_l (LambdaOf D)). Qed.
Next Obligation. apply (ee_assoc (LambdaOf D)). Qed.

Context (E : HasEquations D).
Let T := MakeLambdaTheory D E.
Context (laws : ∀ X Y (f g : @Expr D X Y),
  ExprEq (LambdaOf D) f g ↔ ExprEq T f g).

#[program]
Definition DeductionToExprF
  : Fct DeductionCat (ExprCat T)
  := MakeFct
    {|fobj X := X
    ; fmap _ _ := proof_expr
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g h. apply (fst (laws _ _ _ _)). exact h.
Qed.
Next Obligation. apply ee_refl. Qed.
Next Obligation. apply ee_refl. Qed.

#[program]
Definition ExprToDeductionF
  : Fct (ExprCat T) DeductionCat
  := MakeFct
    {|fobj X := X
    ; fmap _ _ := expr_proof
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g h. apply (snd (laws _ _ _ _)).
  eapply ee_trans; [apply proof_expr_roundtrip |].
  eapply ee_trans; [exact h |]. apply ee_sym.
  apply proof_expr_roundtrip.
Qed.
Next Obligation. apply ee_refl. Qed.
Next Obligation. apply ee_refl. Qed.

Definition DeductionExprIso
  : DeductionCat ≅[CatCat] ExprCat T.
Proof.
  exists (CatCatHom DeductionToExprF), (CatCatHom ExprToDeductionF).
  split.
  - unshelve notypeclasses refine
      (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
    + exact (λ X, id).
    + intros X Y f. rewrite comp_id_l, comp_id_r.
      exact (expr_proof_roundtrip D f).
    + intro X. exists id. split; apply comp_id_l.
  - unshelve notypeclasses refine
      (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
    + exact (λ X, id).
    + intros X Y f. rewrite comp_id_l, comp_id_r.
      exact (proof_expr_roundtrip T f).
    + intro X. exists id. split; apply comp_id_l.
Defined.

End Proofs.

Definition DeductionLambdaIso (D : DeductiveSystem)
  : DeductionCat D ≅[CatCat] ExprCat (LambdaOf D)
  := DeductionExprIso D (LambdaTheory_hasEquations (LambdaOf D))
    (λ _ _ _ _, ((λ h, h), (λ h, h))).

Definition DeductionCCC (D : DeductiveSystem)
  : CCC
  := EquivalenceCCC (C := ExprCCC (LambdaOf D))
    (iso_symm (DeductionLambdaIso D)).

Definition DeductionLambdaCCCIso@{b h e l +} (D : DeductiveSystem)
  : DeductionCCC D
    ≅[CCCCat@{_ l e l b h e l _ _ e}] ExprCCC (LambdaOf D)
  := EquivalenceCCCIso (DeductionLambdaIso D).

Definition LambdaDeductionCCCIso@{b h e l +} (T : LambdaTheory)
  : DeductionCCC (DeductionOf T)
    ≅[CCCCat@{_ l e l b h e l _ _ e}] ExprCCC T
  := EquivalenceCCCIso
    (DeductionExprIso (DeductionOf T)
      (LambdaTheory_hasEquations T)
      (λ _ _ f g, term_axioms_roundtrip T f g)).

(** ** Translations between Entire Theories

    A weak translation of deductive systems acts on formulas
    and derivations, respects proof equations and cut, and
    preserves the three connectives up to the canonical CCC
    comparisons. Parallel translations are compared by natural
    isomorphism. *)

(** ** 理论之间的翻译

    演绎系统的弱翻译作用于公式和推导，保持证明等式与切，
    并在规范的笛卡尔闭比较同构下保持三个联结词。
    平行翻译按自然同构比较。 *)

Definition WeakDeductiveSystemCat@{b h e l +}
  : Cat
  := @InducedCat CCCCat@{_ l e l b h e l _ _ e}
    DeductiveSystem@{h b e} DeductionCCC.
