From Cats Require Export
  CHL.Simple.Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_tm_scope.

(** * Proof Trees in the Simple Fragment

    Work over arbitrary labels. The indices constrain intermediate
    formulas as well as the conclusion of the derivation. *)

(** * 简单片段中的证明树

    标签可以任取。索引既约束推导的结论，也约束中间公式。 *)

Section Trees.
Context {V : Type}.

(** A tree with simple endpoints may still leave the fragment. *)

(** 两端都属于简单片段的推导树仍可能离开该片段。 *)

Definition Tree (Γ : Ctx V) (A : Ty V)
  := premises_of_ctx Γ ⊢ᵢ formula_of_ty A.

(** Certify the rules of an existing IPC derivation. In
    particular, a projection records the other factor and
    application records its argument type. *)

(** 为已有的 IPC 推导逐条验证规则。
    特别地，投影记录另一个因子，应用记录实参类型。 *)

Inductive InFragment : ∀ {Γ A}, Tree Γ A → Type :=
  | frag_var {Γ A} (x : Var Γ A)
      : @InFragment Γ A (hyp (hyp_of_var x))
  | frag_unit {Γ}
      : @InFragment Γ ty_unit truth_i
  | frag_pair {Γ A B} {p : Tree Γ A} {q : Tree Γ B}
      : InFragment p → InFragment q →
        @InFragment Γ (ty_prod A B) (and_i p q)
  | frag_fst {Γ A B} {p : Tree Γ (ty_prod A B)}
      : InFragment p → @InFragment Γ A (and_l p)
  | frag_snd {Γ A B} {p : Tree Γ (ty_prod A B)}
      : InFragment p → @InFragment Γ B (and_r p)
  | frag_lam {Γ A B} {p : Tree (Γ ▻ A) B}
      : InFragment p →
        @InFragment Γ (ty_arr A B) (imp_i p)
  | frag_app {Γ A B} {p : Tree Γ (ty_arr A B)}
      {q : Tree Γ A}
      : InFragment p → InFragment q →
        @InFragment Γ B (imp_e p q).

(** The forward translation supplies its own certificate. *)

(** 正向翻译同时给出片段归属的见证。 *)

Definition deriv_of_tm_fragment {Γ A} (t : @Tm V Γ A)
  : @InFragment Γ A (deriv_of_tm t).
Proof.
  induction t.
  - exact (frag_var v).
  - exact frag_unit.
  - exact (frag_pair IHt1 IHt2).
  - exact (frag_fst IHt).
  - exact (frag_snd IHt).
  - exact (frag_lam IHt).
  - exact (frag_app IHt1 IHt2).
Defined.

(** Read the certified tree without normalizing any redex. *)

(** 读回通过验证的推导树，保留所有可约式。 *)

Definition tm_of_deriv {Γ A} {p : Tree Γ A}
    (h : InFragment p)
  : Tm Γ A.
Proof.
  induction h.
  - exact (# x).
  - exact ⋆.
  - exact ⟨IHh1, IHh2⟩.
  - exact (π₁ IHh).
  - exact (π₂ IHh).
  - exact (ƛ IHh).
  - exact (IHh1 · IHh2).
Defined.

(** The round trips compare raw terms and raw IPC trees. *)

(** 两个往返等式分别比较原始项和原始 IPC 推导树。 *)

Lemma tm_of_deriv_of_tm {Γ A} (t : @Tm V Γ A)
  : tm_of_deriv (deriv_of_tm_fragment t) = t.
Proof.
  induction t; cbn; f_equal; assumption.
Qed.

Lemma deriv_of_tm_of_deriv {Γ A} {p : Tree Γ A}
    (h : InFragment p)
  : deriv_of_tm (tm_of_deriv h) = p.
Proof.
  induction h; cbn; f_equal; assumption.
Qed.

End Trees.

(** ** Uniqueness of Decoding

    To compare two certificates, first forget both of them.
    Observe the unannotated tree at common STLC indices.
    The unit placeholders for falsity and disjunction only
    make these indices total. They never occur on translated
    types. The round trip on indices gives injectivity without
    deciding label equality or equating equality proofs. *)

(** ** 解码的唯一性

    比较两份见证时，先将它们都忘掉，在相同的 STLC 索引处
    观察原始推导树。用单位类型占据假和析取的位置，只是为了
    对所有公式都能给出索引。翻译得到的类型中不会用到这些
    占位。利用索引上的往返等式即可证明单射性，无须判定
    标签相等，也无须假设相等证明唯一。 *)

Section Faithful.
Context {V : Type}.

Local Fixpoint index_ty (P : Formula V)
  : Ty V
  := match P with
     | atom p => ty_base p
     | ⊤ᵢ | ⊥ᵢ | _ ∨ᵢ _ => ty_unit
     | Q ∧ᵢ R => ty_prod (index_ty Q) (index_ty R)
     | Q ⇒ᵢ R => ty_arr (index_ty Q) (index_ty R)
     end.

Local Fixpoint index_ctx (G : list (Formula V))
  : Ctx V
  := match G with
     | nil => ∅
     | P :: D => index_ctx D ▻ index_ty P
     end.

Local Definition index_var {G P} (x : Hyp G P)
  : Var (index_ctx G) (index_ty P).
Proof.
  induction G as [|Q G ih].
  - destruct x.
  - destruct x as [e|x].
    + destruct e. right. exact new_var.
    + left. exact (ih x).
Defined.

Local Definition lift2 {X Y Z : Type} (f : X → Y → Z)
    (x : option X) (y : option Y)
  : option Z
  := match x, y with
     | Some a, Some b => Some (f a b)
     | _, _ => None
     end.

(** Observe a tree without consulting a certificate. Unsupported
    rules return [None]. This auxiliary map only needs to recover
    terms in the image of the translation. *)

(** 无须片段见证即可观察推导树。遇到片段之外的规则返回 [None]。
    此辅助映射只需在翻译的像上恢复原项。 *)

Local Definition observe {G P} (p : G ⊢ᵢ P)
  : option (Tm (index_ctx G) (index_ty P)).
Proof.
  induction p.
  - exact (Some (# (index_var h))).
  - exact (Some ⋆).
  - exact None.
  - exact (lift2 tm_pair IHp1 IHp2).
  - exact (option_map tm_fst IHp).
  - exact (option_map tm_snd IHp).
  - exact None.
  - exact None.
  - exact None.
  - exact (option_map tm_lam IHp).
  - exact (lift2 tm_app IHp1 IHp2).
  - exact None.
Defined.

(** Transport depends on the computation of congruence at
    reflexivity. Keep the path constructor transparent. *)

(** 搬移依赖于同余性在自反见证上的计算，故保持此构造透明。 *)

Local Definition cong2 {X Y Z : Type} (f : X → Y → Z)
    {x x' y y'} (e : x = x') (d : y = y')
  : f x y = f x' y'.
Proof. destruct e, d. reflexivity. Defined.

Local Fixpoint index_ty_id (A : Ty V)
  : A = index_ty (formula_of_ty A)
  := match A with
     | ty_base _ | ty_unit => eq_refl
     | ty_prod X Y =>
         cong2 ty_prod (index_ty_id X) (index_ty_id Y)
     | ty_arr X Y =>
         cong2 ty_arr (index_ty_id X) (index_ty_id Y)
     end.

Local Fixpoint index_ctx_id (Γ : Ctx V)
  : Γ = index_ctx (premises_of_ctx Γ)
  := match Γ with
     | ∅ => eq_refl
     | Δ ▻ A => cong2 ctx_snoc (index_ctx_id Δ) (index_ty_id A)
     end.

Local Definition reindex (F : Ctx V → Ty V → Type)
    {Γ Δ A B} (e : Γ = Δ) (f : A = B)
  : F Γ A → F Δ B.
Proof. destruct e, f. exact (λ x, x). Defined.

Local Lemma index_var_id {Γ A} (v : @Var V Γ A)
  : index_var (hyp_of_var v)
    = reindex Var (index_ctx_id Γ) (index_ty_id A) v.
Proof.
  induction Γ as [|Γ ih U].
  - destruct v.
  - destruct v as [x|e].
    + cbn. unfold index_var, hyp_of_var in ih. rewrite ih. clear ih.
      destruct (index_ctx_id Γ), (index_ty_id U),
        (index_ty_id A). reflexivity.
    + destruct e. cbn. clear ih.
      destruct (index_ctx_id Γ), (index_ty_id U).
      reflexivity.
Qed.

Local Lemma observe_tm {Γ A} (t : @Tm V Γ A)
  : observe (deriv_of_tm t)
    = Some (reindex Tm (index_ctx_id Γ) (index_ty_id A) t).
Proof.
  induction t.
  1: {
    cbn. rewrite index_var_id.
    destruct (index_ctx_id Γ), (index_ty_id A).
    reflexivity.
  }
  1: { cbn. destruct (index_ctx_id Γ). reflexivity. }
  1: refine (eq_trans (f_equal2 (lift2 tm_pair) IHt1 IHt2) _).
  2: refine (eq_trans (f_equal (option_map tm_fst) IHt) _).
  3: refine (eq_trans (f_equal (option_map tm_snd) IHt) _).
  4: refine (eq_trans (f_equal (option_map tm_lam) IHt) _).
  5: refine (eq_trans (f_equal2 (lift2 tm_app) IHt1 IHt2) _).
  all: cbn; fold (formula_of_ty A) (formula_of_ty U)
    (premises_of_ctx Γ) index_ty index_ctx.
  all: clear - Γ A U.
  all: destruct (index_ctx_id Γ), (index_ty_id A),
    (index_ty_id U); reflexivity.
Qed.

Local Lemma reindex_inj {Γ Δ A B}
    (e : Γ = Δ) (f : A = B) (t u : @Tm V Γ A)
  : reindex Tm e f t = reindex Tm e f u → t = u.
Proof. destruct e, f. exact (λ h, h). Qed.

(** Translation distinguishes terms even for arbitrary labels. *)

(** 即便标签类型任意，翻译仍能区分不同的项。 *)

Lemma deriv_of_tm_inj {Γ A} (t u : @Tm V Γ A)
  : deriv_of_tm t = deriv_of_tm u → t = u.
Proof.
  intro h. apply (f_equal observe) in h.
  rewrite !observe_tm in h.
  injection h as e. exact (reindex_inj _ _ _ _ e).
Qed.

(** The tree determines the result independently of which
    certificate we use. *)

(** 读回的项仅由推导树确定，与所用的片段见证无关。 *)

Lemma tm_of_deriv_unique {Γ A} {p : @Tree V Γ A}
    (h k : InFragment p)
  : tm_of_deriv h = tm_of_deriv k.
Proof.
  apply deriv_of_tm_inj.
  rewrite !deriv_of_tm_of_deriv. reflexivity.
Qed.

End Faithful.
