From Stdlib Require Import
  List.
From Cats Require Import
  Logic.IPC.Deduction
  Cat.Isomorphism.
From Cats.Set Require Import
  Category.Core
  Subset
  Induced.
From Cats Require Export
  Logic.IPC.CCC.Category.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.

(** * Inclusion into Full IPC

    Translate the grammar and each deduction rule. The position
    of an assumption distinguishes repeated formulas. *)

(** * 嵌入完整 IPC

    逐个翻译联结词和自然演绎规则。按假设的位置区分重复的公式。 *)

Section Inclusion.
Context {V : Type}.

Fixpoint embed_formula (A : Formula V)
  : IPC.Core.Formula V
  := match A with
     | atom x => IPC.Core.atom x
     | truth => IPC.Core.truth
     | conjF B C => IPC.Core.conjF (embed_formula B) (embed_formula C)
     | implF B C => IPC.Core.implF (embed_formula B) (embed_formula C)
     end.

Definition embed_context (Γ : list (Formula V))
  := List.map embed_formula Γ.

Definition embed_hyp (Γ : list (Formula V))
  : ∀ A, Hyp Γ A → Hyp (embed_context Γ) (embed_formula A).
Proof.
  induction Γ as [|B Γ ih]; intros A x.
  - destruct x.
  - destruct x as [e|x].
    + destruct e. exact (inl here).
    + exact (inr (ih A x)).
Defined.

Definition embed_deriv {Γ A} (p : @Deriv V Γ A)
  : IPC.Core.Deriv (embed_context Γ) (embed_formula A).
Proof.
  induction p.
  - exact (IPC.Core.hyp (embed_hyp Γ A h)).
  - exact IPC.Core.truth_i.
  - exact (IPC.Core.and_i IHp1 IHp2).
  - exact (IPC.Core.and_l IHp).
  - exact (IPC.Core.and_r IHp).
  - exact (IPC.Core.imp_i IHp).
  - exact (IPC.Core.imp_e IHp1 IHp2).
Defined.

(** Inclusion commutes with simultaneous substitution when
    the two assignments agree on each original position.
    At an implication the new position maps to itself. *)

(** 当两份代换在每个原假设位置上一致时，嵌入与同时代换交换。
    在蕴涵引入处，新位置映到自身。 *)

Lemma embed_rename {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (r : ∀ T, Hyp Γ T → Hyp Δ T)
      (s : ∀ T, Hyp (embed_context Γ) T → Hyp (embed_context Δ) T),
    (∀ T x, embed_hyp Δ T (r T x) = s _ (embed_hyp Γ T x)) →
    embed_deriv (rename r p) = Deduction.rename s (embed_deriv p).
Proof.
  induction p; intros Δ r s k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2]; try exact k.
  intros T [u|x].
  - destruct u. reflexivity.
  - cbn. rewrite k. reflexivity.
Qed.

Lemma embed_substitute {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (r : Assignment Γ Δ)
      (s : ∀ T, Hyp (embed_context Γ) T →
        IPC.Core.Deriv (embed_context Δ) T),
    (∀ T x, embed_deriv (r T x) = s _ (embed_hyp Γ T x)) →
    embed_deriv (substitute r p)
      = Deduction.substitute s (embed_deriv p).
Proof.
  induction p; intros Δ r s k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2]; try exact k.
  intros T [u|x].
  - destruct u. reflexivity.
  - cbn. rewrite <- k.
    exact (embed_rename (r T x) (A :: Δ) (λ _ y, inr y)
      (λ _ y, inr y) (λ _ _, eq_refl)).
Qed.

Lemma embed_cut {Γ A B} (p : @ProofArrow V A B)
    (q : Γ ⊢ᵢ A)
  : embed_deriv (proof_cut p q)
    = cut (embed_deriv q) (embed_deriv p).
Proof.
  unfold proof_cut, cut.
  apply (embed_substitute p Γ (single_assignment q)).
  intros T [u|[]]. destruct u. reflexivity.
Qed.

End Inclusion.

(** ** Recognizing the Image

    Membership supplies a preimage of this exact tree. Merely
    having the same conclusion would also admit detours through
    disjunction or falsity. *)

(** ** 识别嵌入的像

    隶属见证给出这棵树本身的原像。若只要求结论相同，
    就不能排除经由析取或假命题的绕路。 *)

Section Image.
Universe b.
Context {V : Type@{b}}.

Definition InFragment {Γ : list (Formula V)} {A : Formula V}
    (p : IPC.Core.Deriv (embed_context Γ) (embed_formula A))
  := ∃ q : Γ ⊢ᵢ A, embed_deriv q = p.

(** A partial observer suffices for injectivity. Outside the
    image, truth is a placeholder for unsupported indices.
    Only [InFragment] certifies exact membership. *)

(** 证明单射性只需一个部分观察函数。对像以外的指标，
    暂用真命题占位。精确的隶属条件由 [InFragment] 给出。 *)

Local Fixpoint index (P : IPC.Core.Formula V)
  : Formula V
  := match P with
     | IPC.Core.atom p => atom p
     | IPC.Core.truth | IPC.Core.falsity
     | IPC.Core.disjF _ _ => truth
     | IPC.Core.conjF Q R => conjF (index Q) (index R)
     | IPC.Core.implF Q R => implF (index Q) (index R)
     end.

Local Definition index_hyp {G P} (x : Hyp G P)
  : Hyp (List.map index G) (index P).
Proof.
  induction G as [|Q G ih].
  - destruct x.
  - destruct x as [e|x].
    + destruct e. left. exact here.
    + right. exact (ih x).
Defined.

Local Definition lift2 {X Y Z : Type} (f : X → Y → Z)
    (x : option X) (y : option Y)
  : option Z
  := match x, y with
     | Some a, Some b => Some (f a b)
     | _, _ => None
     end.

Local Definition observe {G P} (p : @IPC.Core.Deriv V G P)
  : option (List.map index G ⊢ᵢ index P).
Proof.
  induction p.
  - exact (Some (hyp (index_hyp h))).
  - exact (Some truth_i).
  - exact None.
  - exact (lift2 and_i IHp1 IHp2).
  - exact (option_map and_l IHp).
  - exact (option_map and_r IHp).
  - exact None.
  - exact None.
  - exact None.
  - exact (option_map imp_i IHp).
  - exact (lift2 imp_e IHp1 IHp2).
  - exact None.
Defined.

Local Definition path2 {X Y Z : Type} (f : X → Y → Z)
    {x x' y y'} (e : x = x') (d : y = y')
  : f x y = f x' y'.
Proof. destruct e, d. reflexivity. Defined.

Local Fixpoint index_id (A : Formula V)
  : A = index (embed_formula A)
  := match A with
     | atom _ | truth => eq_refl
     | conjF X Y => path2 conjF (index_id X) (index_id Y)
     | implF X Y => path2 implF (index_id X) (index_id Y)
     end.

Local Fixpoint context_id (Γ : list (Formula V))
  : Γ = List.map index (List.map embed_formula Γ)
  := match Γ with
     | nil => eq_refl
     | A :: Δ => path2 (@cons _) (index_id A) (context_id Δ)
     end.

Local Definition transport (F : list (Formula V) → Formula V → Type)
    {Γ Δ A B} (e : Γ = Δ) (f : A = B)
  : F Γ A → F Δ B.
Proof. destruct e, f. exact (λ x, x). Defined.

Local Lemma index_hyp_id {Γ : list (Formula V)} {A} (x : Hyp Γ A)
  : index_hyp (embed_hyp Γ A x)
    = transport Hyp (context_id Γ) (index_id A) x.
Proof.
  induction Γ as [|U Γ ih].
  - destruct x.
  - destruct x as [e|x].
    + destruct e. cbn. clear ih.
      destruct (context_id Γ), (index_id U). reflexivity.
    + cbn. unfold index_hyp, embed_hyp in ih. rewrite ih. clear ih.
      destruct (context_id Γ), (index_id U), (index_id A).
      reflexivity.
Qed.

Local Lemma observe_embed {Γ A} (p : @Deriv V Γ A)
  : observe (embed_deriv p)
    = Some (transport Deriv (context_id Γ) (index_id A) p).
Proof.
  induction p.
  1: { cbn. rewrite index_hyp_id. unfold embed_context.
    destruct (context_id Γ), (index_id A). reflexivity. }
  1: { cbn. unfold embed_context.
    destruct (context_id Γ). reflexivity. }
  1: refine (eq_trans (f_equal2 (lift2 and_i) IHp1 IHp2) _).
  2: refine (eq_trans (f_equal (option_map and_l) IHp) _).
  3: refine (eq_trans (f_equal (option_map and_r) IHp) _).
  4: refine (eq_trans (f_equal (option_map imp_i) IHp) _).
  5: refine (eq_trans (f_equal2 (lift2 imp_e) IHp1 IHp2) _).
  all: clear - Γ A B.
  all: cbn; unfold embed_context;
    fold (embed_formula A) (embed_formula B) index
      (List.map embed_formula Γ)
      (List.map index (List.map embed_formula Γ));
    destruct (context_id Γ), (index_id A), (index_id B);
    reflexivity.
Qed.

Lemma embed_deriv_inj {Γ A} (p q : @Deriv V Γ A)
  : embed_deriv p = embed_deriv q → p = q.
Proof.
  intro h. apply (f_equal observe) in h.
  rewrite !observe_embed in h. injection h as e.
  unfold embed_context in e.
  destruct (context_id Γ), (index_id A). exact e.
Qed.

End Image.

(** ** Two Equalities on the Image

    Raw equality compares the full trees. For proof equality
    use the existing IPC equations on their unique preimages. *)

(** ** 嵌入像上的两种相等

    原始相等比较完整推导树。证明相等则沿用唯一原像上的 IPC 等式。 *)

Section Representations.
Universes b e.
Context {V : Type@{b}} (Γ : list (Formula V)) (A : Formula V).

Local Definition syntax_set (X : Type@{b})
  : SetC@{b e}
  := MakeSetC X
    {|set_equiv := eq
    ; set_equivalence := ltac:(split; red; intros; congruence)
    |}.

Definition FragmentTrees
  : SetC@{b e}
  := SubsetS (syntax_set
       (IPC.Core.Deriv (embed_context Γ) (embed_formula A)))
       InFragment.

Lemma fragment_unique (p q : FragmentTrees)
    (h : p.1 = q.1)
  : p.2.1 = q.2.1.
Proof.
  apply embed_deriv_inj. rewrite p.2.2, q.2.2. exact h.
Qed.

#[program]
Definition FragmentTreeIso
  : FragmentTrees ≅[SetCat] syntax_set (Γ ⊢ᵢ A)
  := (MakeFunS_resp {|resp_func p := p.2.1|};
      (MakeFunS_resp {|resp_func q := (embed_deriv q; (q; eq_refl))|};
       _)).
Next Obligation. exact fragment_unique. Qed.
Next Obligation. intros p q h. exact (f_equal embed_deriv h). Qed.
Next Obligation.
  split; [intro p; exact p.2.2|intro; reflexivity].
Qed.

Definition FragmentProofs
  := InducedS (ProofS@{b e _} V Γ A) FragmentTrees (λ p, p.2.1).

#[program]
Definition FragmentProofIso
  : FragmentProofs ≅[SetCat] ProofS@{b e _} V Γ A
  := (MakeFunS_resp {|resp_func p := p.2.1|};
      (MakeFunS_resp {|resp_func q := (embed_deriv q; (q; eq_refl))|};
       _)).
Next Obligation. intros p q h. exact h. Qed.
Next Obligation. intros p q h. exact h. Qed.
Next Obligation. split; intro p; apply pe_refl. Qed.

End Representations.
