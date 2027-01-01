From Cats Require Export
  Logic.IPC.CCC.Core
  STLC.Syntax.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_tm_scope.

(** * Independent Syntaxes

    Translate formulas to types, lists of premises to snoc
    contexts, and proofs to terms. Both directions preserve
    the chosen position of a repeated assumption. *)

(** * 独立的语法

    把公式译为类型，前提列表译为右端扩张的上下文，证明译为项。
    两个方向都保持重复假设中选定的位置。 *)

Section Translation.
Context {V : Type}.

Fixpoint to_type (A : Formula V)
  : Ty V
  := match A with
     | atom x => ty_base x
     | truth => ty_unit
     | conjF B C => ty_prod (to_type B) (to_type C)
     | implF B C => ty_arr (to_type B) (to_type C)
     end.

Fixpoint to_formula (A : Ty V)
  : Formula V
  := match A with
     | ty_base x => atom x
     | ty_unit => truth
     | ty_prod B C => to_formula B ∧ᵢ to_formula C
     | ty_arr B C => to_formula B ⇒ᵢ to_formula C
     end.

Fixpoint to_context (Γ : list (Formula V))
  : Ctx V
  := match Γ with
     | nil => ∅
     | A :: Δ => to_context Δ ▻ to_type A
     end.

Fixpoint to_premises (Γ : Ctx V)
  : list (Formula V)
  := match Γ with
     | ∅ => nil
     | Δ ▻ A => to_formula A :: to_premises Δ
     end.

Definition to_var {Γ A} (x : Hyp Γ A)
  : @Var V (to_context Γ) (to_type A).
Proof.
  induction Γ as [|B Γ ih].
  - destruct x.
  - destruct x as [e|x].
    + destruct e. right. exact new_var.
    + left. exact (ih x).
Defined.

Definition to_hyp {Γ A} (x : @Var V Γ A)
  : Hyp (to_premises Γ) (to_formula A).
Proof.
  induction Γ as [|Γ ih B].
  - destruct x.
  - destruct x as [x|e].
    + right. exact (ih x).
    + destruct e. left. exact here.
Defined.

Definition to_term {Γ A} (p : @Deriv V Γ A)
  : Tm (to_context Γ) (to_type A).
Proof.
  induction p.
  - exact (# (to_var h)).
  - exact ⋆.
  - exact ⟨IHp1, IHp2⟩.
  - exact (π₁ IHp).
  - exact (π₂ IHp).
  - exact (ƛ IHp).
  - exact (IHp1 · IHp2).
Defined.

Definition to_proof {Γ A} (t : @Tm V Γ A)
  : to_premises Γ ⊢ᵢ to_formula A.
Proof.
  induction t.
  - exact (hyp (to_hyp v)).
  - exact truth_i.
  - exact (and_i IHt1 IHt2).
  - exact (and_l IHt).
  - exact (and_r IHt).
  - exact (imp_i IHt).
  - exact (imp_e IHt1 IHt2).
Defined.

End Translation.

(** ** Transport across the Index Equations

    The two grammars have different indices. Compute the
    paths structurally so transport reduces on constructors.
    No uniqueness of equality witnesses is needed. *)

(** ** 沿指标等式搬移

    两套语法的指标不同。按结构计算等式，使搬移在构造子上
    能够归约。无须等式见证唯一。 *)

Section Indices.
Context {V : Type}.

Local Definition cong2 {X Y Z : Type} (f : X → Y → Z)
    {x x' y y'} (e : x = x') (d : y = y')
  : f x y = f x' y'.
Proof. destruct e, d. reflexivity. Defined.

Fixpoint formula_roundtrip (A : Formula V)
  : A = to_formula (to_type A)
  := match A with
     | atom _ | truth => eq_refl
     | conjF B C => cong2 conjF (formula_roundtrip B)
         (formula_roundtrip C)
     | implF B C => cong2 implF (formula_roundtrip B)
         (formula_roundtrip C)
     end.

Fixpoint premises_roundtrip (Γ : list (Formula V))
  : Γ = to_premises (to_context Γ)
  := match Γ with
     | nil => eq_refl
     | A :: Δ => cong2 (@cons _) (formula_roundtrip A)
         (premises_roundtrip Δ)
     end.

Fixpoint type_roundtrip (A : Ty V)
  : A = to_type (to_formula A)
  := match A with
     | ty_base _ | ty_unit => eq_refl
     | ty_prod B C => cong2 ty_prod (type_roundtrip B)
         (type_roundtrip C)
     | ty_arr B C => cong2 ty_arr (type_roundtrip B)
         (type_roundtrip C)
     end.

Fixpoint context_roundtrip (Γ : Ctx V)
  : Γ = to_context (to_premises Γ)
  := match Γ with
     | ∅ => eq_refl
     | Δ ▻ A => cong2 ctx_snoc (context_roundtrip Δ)
         (type_roundtrip A)
     end.

Definition reindex {X Y : Type} (F : X → Y → Type)
    {Γ Δ A B} (e : Γ = Δ) (f : A = B)
  : F Γ A → F Δ B.
Proof. destruct e, f. exact (λ x, x). Defined.

Lemma hyp_roundtrip {Γ : list (Formula V)} {A} (x : Hyp Γ A)
  : to_hyp (to_var x)
    = reindex Hyp (premises_roundtrip Γ) (formula_roundtrip A) x.
Proof.
  induction Γ as [|B Γ ih].
  - destruct x.
  - destruct x as [e|x].
    + destruct e. cbn. clear ih.
      destruct (premises_roundtrip Γ), (formula_roundtrip B).
      reflexivity.
    + cbn. unfold to_var, to_hyp in ih. rewrite ih. clear ih.
      destruct (premises_roundtrip Γ), (formula_roundtrip B),
        (formula_roundtrip A). reflexivity.
Qed.

Lemma var_roundtrip {Γ A} (x : @Var V Γ A)
  : to_var (to_hyp x)
    = reindex Var (context_roundtrip Γ) (type_roundtrip A) x.
Proof.
  induction Γ as [|Γ ih B].
  - destruct x.
  - destruct x as [x|e].
    + cbn. unfold to_var, to_hyp in ih. rewrite ih. clear ih.
      destruct (context_roundtrip Γ), (type_roundtrip B),
        (type_roundtrip A). reflexivity.
    + destruct e. cbn. clear ih.
      destruct (context_roundtrip Γ), (type_roundtrip B).
      reflexivity.
Qed.

(** Translating twice preserves every rule, including detours. *)

(** 往返翻译保留每一步推理，包括引入后立即消去的步骤。 *)

Lemma term_roundtrip {Γ A} (t : @Tm V Γ A)
  : to_term (to_proof t)
    = reindex Tm (context_roundtrip Γ) (type_roundtrip A) t.
Proof.
  induction t.
  1: { refine (eq_trans (f_equal tm_var (var_roundtrip v)) _).
    destruct (context_roundtrip Γ), (type_roundtrip A). reflexivity. }
  1: { change (tm_unit = reindex Tm (context_roundtrip Γ)
      (type_roundtrip ty_unit) tm_unit).
    destruct (context_roundtrip Γ). reflexivity. }
  1: refine (eq_trans (f_equal2 tm_pair IHt1 IHt2) _).
  2: refine (eq_trans (f_equal tm_fst IHt) _).
  3: refine (eq_trans (f_equal tm_snd IHt) _).
  4: refine (eq_trans (f_equal tm_lam IHt) _).
  5: refine (eq_trans (f_equal2 tm_app IHt1 IHt2) _).
  all: clear - Γ A U.
  all: cbn; fold (to_formula A) (to_formula U) (to_premises Γ)
    (to_type (to_formula A)) (to_type (to_formula U))
    (to_context (to_premises Γ)).
  all: destruct (context_roundtrip Γ), (type_roundtrip A),
    (type_roundtrip U); reflexivity.
Qed.

Lemma proof_roundtrip {Γ A} (p : @Deriv V Γ A)
  : to_proof (to_term p)
    = reindex Deriv (premises_roundtrip Γ) (formula_roundtrip A) p.
Proof.
  induction p.
  1: { refine (eq_trans (f_equal hyp (hyp_roundtrip h)) _).
    destruct (premises_roundtrip Γ), (formula_roundtrip A).
    reflexivity. }
  1: { change (truth_i = reindex Deriv (premises_roundtrip Γ)
      (formula_roundtrip truth) truth_i).
    destruct (premises_roundtrip Γ). reflexivity. }
  1: refine (eq_trans (f_equal2 and_i IHp1 IHp2) _).
  2: refine (eq_trans (f_equal and_l IHp) _).
  3: refine (eq_trans (f_equal and_r IHp) _).
  4: refine (eq_trans (f_equal imp_i IHp) _).
  5: refine (eq_trans (f_equal2 imp_e IHp1 IHp2) _).
  all: clear - Γ A B.
  all: cbn; fold (to_type A) (to_type B) (to_context Γ)
    (to_formula (to_type A)) (to_formula (to_type B))
    (to_premises (to_context Γ)).
  all: destruct (premises_roundtrip Γ), (formula_roundtrip A),
    (formula_roundtrip B); reflexivity.
Qed.

End Indices.
