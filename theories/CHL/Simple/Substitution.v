From Cats.CHL.Simple Require Export Fragment.
From Cats.Logic.IPC Require Export Deduction.
From Cats.STLC Require Export Substitution.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_ren_scope.
#[local]
Open Scope stlc_sub_scope.

(** * Substitution in the Simple Fragment

    Compare the two native actions on variables. The assignments
    need only agree at corresponding positions. *)

(** * 简单片段中的代换

    对照两种语法原有的变量作用。只需在对应位置上逐点相符。 *)

Section Translation.
Context {V : Type}.

(** Extend renaming through an implication introduction. *)

(** 将重命名延伸至蕴含引入的前提。 *)

Lemma deriv_of_tm_rename {Γ A} (t : @Tm V Γ A)
    {Δ} (ρ : Ren Δ Γ)
    (r : ∀ P, Hyp (premises_of_ctx Γ) P →
      Hyp (premises_of_ctx Δ) P)
    (H : ∀ B x, r _ (hyp_of_var x) = hyp_of_var (ρ B x))
  : Deduction.rename r (deriv_of_tm t) = deriv_of_tm (t⟨ρ⟩).
Proof.
  revert Δ ρ r H. induction t; intros Δ ρ r H.
  - exact (f_equal hyp (H _ v)).
  - reflexivity.
  - exact (f_equal2 and_i (IHt1 _ ρ r H) (IHt2 _ ρ r H)).
  - exact (f_equal and_l (IHt _ ρ r H)).
  - exact (f_equal and_r (IHt _ ρ r H)).
  - refine (f_equal imp_i (IHt (Δ ▻ A) ρ^↑Ren _ _)).
    intros B [x|e].
    + exact (f_equal inr (H _ x)).
    + destruct e. reflexivity.
  - exact (f_equal2 imp_e (IHt1 _ ρ r H) (IHt2 _ ρ r H)).
Qed.

Lemma deriv_of_tm_weaken {Γ A B} (t : @Tm V Γ A)
  : weaken (B := formula_of_ty B) (deriv_of_tm t)
    = deriv_of_tm (Γ := Γ ▻ B) (t⟨wkRen⟩).
Proof.
  exact (deriv_of_tm_rename t (ren_weaken (A := B))
    (λ _ x, inr x) (λ _ _, eq_refl)).
Qed.

(** Under a binder the old proofs are weakened, while
    the fresh assumption still proves itself. *)

(** 在绑定变量之下，原证明被弱化，新假设仍由自身证明。 *)

Lemma deriv_of_tm_subst {Γ A} (t : @Tm V Γ A)
    {Δ} (σ : Sub Δ Γ)
    (s : ∀ P, Hyp (premises_of_ctx Γ) P →
      (premises_of_ctx Δ ⊢ᵢ P))
    (H : ∀ B x, s _ (hyp_of_var x) = deriv_of_tm (σ B x))
  : substitute s (deriv_of_tm t) = deriv_of_tm t[σ].
Proof.
  revert Δ σ s H. induction t; intros Δ σ s H.
  - exact (H _ v).
  - reflexivity.
  - exact (f_equal2 and_i (IHt1 _ σ s H) (IHt2 _ σ s H)).
  - exact (f_equal and_l (IHt _ σ s H)).
  - exact (f_equal and_r (IHt _ σ s H)).
  - refine (f_equal imp_i (IHt (Δ ▻ A) σ^↑Sub _ _)).
    intros B [x|e].
    + exact (eq_trans (f_equal weaken (H _ x))
        (deriv_of_tm_weaken (σ _ x))).
    + destruct e. reflexivity.
  - exact (f_equal2 imp_e (IHt1 _ σ s H) (IHt2 _ σ s H)).
Qed.

End Translation.

(** ** Substitution of Certified Proofs

    The certificate belongs to the chosen IPC tree. Equality
    of trees suffices to transport it along a computation. *)

(** ** 带见证证明的代换

    见证依附于选定的 IPC 推导树，沿树的计算等式即可搬移。 *)

Section Proofs.
Universe b.
Context {V : Type@{b}}.

(** Keep the tree and its certificate at the label bound.
    The empty IPC axiom family needs only [Set]. *)

(** 推导树与片段见证使用标签的宇宙界。
    IPC 的空公理族只需 [Set]。 *)

Definition SimpleProof (Γ : Ctx V) (A : Ty V)
  := ∃ p : Tree Γ A, InFragment@{b Set b Set} p.

Definition encode {Γ A} (t : @Tm V Γ A)
  : SimpleProof Γ A
  := (deriv_of_tm t; deriv_of_tm_fragment t).

Definition decode {Γ A} (p : SimpleProof Γ A)
  : Tm Γ A
  := tm_of_deriv p.2.

Lemma encode_decode {Γ A} (p : SimpleProof Γ A)
  : (encode (decode p)).1 = p.1.
Proof. exact (deriv_of_tm_of_deriv p.2). Qed.

Lemma decode_encode {Γ A} (t : @Tm V Γ A)
  : decode (encode t) = t.
Proof. exact (tm_of_deriv_of_tm t). Qed.

Lemma decode_ext {Γ A} (p q : SimpleProof Γ A)
  : p.1 = q.1 → decode p = decode q.
Proof.
  intro h. apply deriv_of_tm_inj.
  rewrite <- (encode_decode p), <- (encode_decode q) in h.
  exact h.
Qed.

(** Convert a variable assignment to a hypothesis assignment
    by visiting the context from its newest entry. *)

(** 从最新条目开始遍历上下文，把变量赋值转换为假设赋值。 *)

Definition ProofSub (Δ Γ : Ctx V)
  := ∀ A, Var Γ A → SimpleProof Δ A.

Definition proof_env {Δ Γ} (s : ProofSub Δ Γ)
  : ∀ P, Hyp (premises_of_ctx Γ) P → (premises_of_ctx Δ ⊢ᵢ P).
Proof.
  induction Γ as [|Γ ih A]; intros P h.
  - destruct h.
  - destruct h as [e|x].
    + destruct e. exact (s A var_zero).1.
    + exact (ih (λ B v, s B (var_succ v)) _ x).
Defined.

Lemma proof_env_var {Δ Γ} (s : ProofSub Δ Γ) A x
  : proof_env s _ (hyp_of_var x) = (s A x).1.
Proof.
  revert s. induction Γ as [|Γ ih U]; intro s.
  - destruct x.
  - destruct x as [x|e].
    + exact (ih x (λ B v, s B (var_succ v))).
    + destruct e. reflexivity.
Qed.

Definition decode_sub {Δ Γ} (s : ProofSub Δ Γ)
  : Sub Δ Γ
  := λ A x, decode (s A x).

Lemma substitute_tree {Γ Δ A} (p : SimpleProof Γ A)
    (s : ProofSub Δ Γ)
  : substitute (proof_env s) p.1
    = deriv_of_tm (subst (decode p) (decode_sub s)).
Proof.
  rewrite <- (encode_decode p).
  apply deriv_of_tm_subst. intros B x.
  rewrite proof_env_var. symmetry. apply encode_decode.
Qed.

Definition proof_subst {Γ Δ A} (p : SimpleProof Γ A)
    (s : ProofSub Δ Γ)
  : SimpleProof Δ A.
Proof.
  exists (substitute (proof_env s) p.1).
  rewrite substitute_tree. apply deriv_of_tm_fragment.
Defined.

Lemma decode_subst {Γ Δ A} (p : SimpleProof Γ A)
    (s : ProofSub Δ Γ)
  : decode (proof_subst p s) = subst (decode p) (decode_sub s).
Proof.
  rewrite <- (decode_encode (subst _ _)).
  apply decode_ext. exact (substitute_tree p s).
Qed.

(** Discharge only the newest premise. The older variables
    and the fresh marker are distinguished by position. *)

(** 只消去最新的前提。旧变量和新标记按位置区分。 *)

Definition proof_single {Γ A} (p : SimpleProof Γ A)
  : ProofSub Γ (Γ ▻ A).
Proof.
  intros B [x|e].
  - exact (hyp (hyp_of_var x); frag_var x).
  - destruct e. exact p.
Defined.

Lemma decode_single {Γ A B} (p : SimpleProof (Γ ▻ A) B)
    (q : SimpleProof Γ A)
  : decode (proof_subst p (proof_single q))
    = (decode p)[decode q/].
Proof.
  rewrite decode_subst. apply subst_ext.
  intros U [x|e]; [reflexivity|destruct e; reflexivity].
Qed.

(** Weakening uses IPC renaming, including under binders. *)

(** 弱化使用 IPC 重命名，包括绑定变量之下的情形。 *)

Lemma weaken_tree {Γ A} (B : Ty V) (p : SimpleProof Γ A)
  : weaken (B := formula_of_ty B) p.1
    = deriv_of_tm (Γ := Γ ▻ B) ((decode p)⟨wkRen⟩).
Proof.
  rewrite <- (encode_decode p).
  exact (deriv_of_tm_weaken (decode p)).
Qed.

Definition proof_weaken {Γ A} (B : Ty V) (p : SimpleProof Γ A)
  : SimpleProof (Γ ▻ B) A.
Proof.
  exists (weaken p.1).
  rewrite (weaken_tree B p). apply deriv_of_tm_fragment.
Defined.

Lemma decode_weaken {Γ A} (B : Ty V) (p : SimpleProof Γ A)
  : decode (proof_weaken B p) = (decode p)⟨wkRen⟩.
Proof.
  apply deriv_of_tm_inj.
  exact (eq_trans (encode_decode (proof_weaken B p))
    (weaken_tree B p)).
Qed.

End Proofs.
