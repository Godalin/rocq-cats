From Cats.CHL.Simple Require Export Substitution.
From Cats Require Import STLC.Set.
From Cats.Set.Category Require Import Core.
From Cats.Cat Require Import Isomorphism.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_ty_scope.
#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ren_scope.

(** * Equations of Natural Deduction

    Pair each rule with its fragment witness. The β rule for
    implication uses IPC substitution, and η uses weakening. *)

(** * 自然演绎的等式

    为每条规则配上片段见证。蕴含的 β 律使用 IPC 代换，
    η 律使用弱化。 *)

Section Rules.
Context {V : Type} {Γ : Ctx V} {A B : Ty V}.

Definition proof_var (x : Var Γ A)
  : SimpleProof Γ A
  := (hyp (hyp_of_var x); frag_var x).

Definition proof_truth
  : SimpleProof Γ ty_unit
  := (truth_i; frag_unit).

Definition proof_pair (p : SimpleProof Γ A) (q : SimpleProof Γ B)
  : SimpleProof Γ (A × B)
  := (and_i p.1 q.1; frag_pair p.2 q.2).

Definition proof_fst (p : SimpleProof Γ (A × B))
  : SimpleProof Γ A
  := (and_l p.1; frag_fst p.2).

Definition proof_snd (p : SimpleProof Γ (A × B))
  : SimpleProof Γ B
  := (and_r p.1; frag_snd p.2).

Definition proof_lam (p : SimpleProof (Γ ▻ A) B)
  : SimpleProof Γ (A ⇒ B)
  := (imp_i p.1; frag_lam p.2).

Definition proof_app (p : SimpleProof Γ (A ⇒ B))
    (q : SimpleProof Γ A)
  : SimpleProof Γ B
  := (imp_e p.1 q.1; frag_app p.2 q.2).

End Rules.

(** The generators refer only to proof operations. The first
    rule ignores differences in the certificates of a tree. *)

(** 生成规则仅使用证明上的运算。首条规则忽略同一棵树的
    片段见证之间的差别。 *)

Inductive ProofEq@{b e +} {V : Type@{b}}
  : ∀ {Γ : Ctx V} {A}, SimpleProof Γ A → SimpleProof Γ A →
      Type@{e} :=
  | proof_eq_tree {Γ A} {p q : SimpleProof Γ A}
      : p.1 = q.1 → ProofEq p q
  | proof_eq_sym {Γ A} {p q : SimpleProof Γ A}
      : ProofEq p q → ProofEq q p
  | proof_eq_trans {Γ A} {p q r : SimpleProof Γ A}
      : ProofEq p q → ProofEq q r → ProofEq p r
  | proof_eq_pair {Γ A B} {p p' : SimpleProof Γ A}
      {q q' : SimpleProof Γ B}
      : ProofEq p p' → ProofEq q q' →
        ProofEq (proof_pair p q) (proof_pair p' q')
  | proof_eq_fst {Γ A B} {p q : SimpleProof Γ (A × B)}
      : ProofEq p q → ProofEq (proof_fst p) (proof_fst q)
  | proof_eq_snd {Γ A B} {p q : SimpleProof Γ (A × B)}
      : ProofEq p q → ProofEq (proof_snd p) (proof_snd q)
  | proof_eq_lam {Γ A B} {p q : SimpleProof (Γ ▻ A) B}
      : ProofEq p q → ProofEq (proof_lam p) (proof_lam q)
  | proof_eq_app {Γ A B} {p p' : SimpleProof Γ (A ⇒ B)}
      {q q' : SimpleProof Γ A}
      : ProofEq p p' → ProofEq q q' →
        ProofEq (proof_app p q) (proof_app p' q')
  | proof_eq_truth {Γ} (p : SimpleProof Γ ty_unit)
      : ProofEq p proof_truth
  | proof_eq_and_β1 {Γ A B} (p : SimpleProof Γ A)
      (q : SimpleProof Γ B)
      : ProofEq (proof_fst (proof_pair p q)) p
  | proof_eq_and_β2 {Γ A B} (p : SimpleProof Γ A)
      (q : SimpleProof Γ B)
      : ProofEq (proof_snd (proof_pair p q)) q
  | proof_eq_and_η {Γ A B} (p : SimpleProof Γ (A × B))
      : ProofEq (proof_pair (proof_fst p) (proof_snd p)) p
  | proof_eq_imp_β {Γ A B} (p : SimpleProof (Γ ▻ A) B)
      (q : SimpleProof Γ A)
      : ProofEq (proof_app (proof_lam p) q)
          (proof_subst p (proof_single q))
  | proof_eq_imp_η {Γ A B} (p : SimpleProof Γ (A ⇒ B))
      : ProofEq (proof_lam (proof_app (proof_weaken A p)
          (proof_var var_zero))) p.

(** ** Comparison of the Two Equational Theories

    Work in both directions by induction on the given equation.
    Each implication equation requires a structural lemma. *)

(** ** 两套等式理论的比较

    两个方向分别对给定的等式推导归纳。
    每条蕴含等式都需要相应的结构引理。 *)

Section Comparison.
Universes b e.
Context {V : Type@{b}} {Γ : Ctx V} {A : Ty V}.

Lemma decode_eq {p q : SimpleProof Γ A}
    (h : ProofEq@{b e} p q)
  : TmEq@{b e _} (decode p) (decode q).
Proof.
  induction h.
  - apply tm_eq_of_eq. apply decode_ext. assumption.
  - exact (tm_eq_sym IHh).
  - exact (tm_eq_trans IHh1 IHh2).
  - exact (tm_eq_pair IHh1 IHh2).
  - exact (tm_eq_fst IHh).
  - exact (tm_eq_snd IHh).
  - exact (tm_eq_lam IHh).
  - exact (tm_eq_app IHh1 IHh2).
  - exact (tm_eq_unit_η (decode p)).
  - exact (tm_eq_product_β1 (decode p) (decode q)).
  - exact (tm_eq_product_β2 (decode p) (decode q)).
  - exact (tm_eq_product_η (decode p)).
  - rewrite decode_single.
    exact (tm_eq_function_β (decode p) (decode q)).
  - change ((ƛ (decode (proof_weaken A p) · (# var_zero)))
      ≈βη decode p).
    rewrite decode_weaken. apply tm_eq_function_η.
Qed.

Lemma encode_eq {t u : Tm Γ A}
    (h : TmEq@{b e _} t u)
  : ProofEq@{b e} (encode t) (encode u).
Proof.
  induction h.
  - apply proof_eq_tree. reflexivity.
  - exact (proof_eq_sym IHh).
  - exact (proof_eq_trans IHh1 IHh2).
  - exact (proof_eq_pair IHh1 IHh2).
  - exact (proof_eq_fst IHh).
  - exact (proof_eq_snd IHh).
  - exact (proof_eq_lam IHh).
  - exact (proof_eq_app IHh1 IHh2).
  - exact (proof_eq_truth (encode t)).
  - exact (proof_eq_and_β1 (encode t) (encode u)).
  - exact (proof_eq_and_β2 (encode t) (encode u)).
  - exact (proof_eq_and_η (encode t)).
  - refine (proof_eq_trans
      (proof_eq_imp_β (encode t) (encode u)) _).
    apply proof_eq_tree.
    rewrite <- (encode_decode (proof_subst _ _)).
    rewrite decode_single, !decode_encode. reflexivity.
  - refine (proof_eq_trans _ (proof_eq_imp_η (encode t))).
    apply proof_eq_tree.
    change (deriv_of_tm (ƛ (t⟨wkRen⟩ · (# var_zero)))
      = imp_i (imp_e (weaken (deriv_of_tm t)) newest)).
    symmetry. exact (f_equal imp_i
      (f_equal (λ d, imp_e d newest)
        (deriv_of_tm_weaken (B := A) t))).
Qed.

Lemma reflect_eq {p q : SimpleProof Γ A}
    (h : TmEq@{b e _} (decode p) (decode q))
  : ProofEq@{b e} p q.
Proof.
  refine (proof_eq_trans _ (proof_eq_trans (encode_eq h) _)).
  - apply proof_eq_tree. symmetry. apply encode_decode.
  - apply proof_eq_tree. apply encode_decode.
Qed.

End Comparison.

(** ** Proof Setoids

    Keep the same raw trees and change their specified equality
    to the independently generated proof equations. *)

(** ** 证明广集

    保留原始推导树，以独立生成的证明等式作为指定相等。 *)

Section ProofSet.
Universes b e.
Context {V : Type@{b}} (Γ : Ctx V) (A : Ty V).

#[program]
Definition ProofS
  : SetC@{b e}
  := MakeSetC (SimpleProof Γ A)
    {|set_equiv := @ProofEq@{b e} V Γ A|}.
Next Obligation.
  split.
  - intro p. apply proof_eq_tree. reflexivity.
  - intros p q h. exact (proof_eq_sym h).
  - intros p q r h k. exact (proof_eq_trans h k).
Qed.

(** The bound for respectful maps is independent of the
    equality level, as required by the presheaf action. *)

(** 保相等映射的宇宙界与相等见证分开，以供预层作用使用。 *)

Universe l.

#[program]
Definition decode_resp
  : FunS_resp@{b l b e b e} ProofS (TmS Γ A)
  := MakeFunS_resp {|resp_func := decode|}.
Next Obligation. intros p q h. exact (decode_eq h). Qed.

#[program]
Definition encode_resp
  : FunS_resp@{b l b e b e} (TmS Γ A) ProofS
  := MakeFunS_resp {|resp_func := encode|}.
Next Obligation. intros t u h. exact (encode_eq h). Qed.

(** The inverse laws hold already at the level of raw trees. *)

(** 互逆律在原始推导树层面就已成立。 *)

Definition proof_term_iso
  : ProofS ≅[SetCat@{b e _ l}] TmS Γ A.
Proof.
  exists decode_resp, encode_resp. split.
  - intro p. apply proof_eq_tree. exact (encode_decode p).
  - intro t. exact (tm_eq_of_eq (decode_encode t)).
Defined.

End ProofSet.

(** The substitution law is derived, including variation
    of the replacement proofs at each position. *)

(** 导出代换的保持律，允许逐点更换代入的证明。 *)

Lemma proof_subst_proper@{b e +} {V : Type@{b}} {Γ Δ : Ctx V}
    {A} {p q : SimpleProof Γ A} {s r : ProofSub Δ Γ}
    (h : ProofEq@{b e} p q)
    (k : ∀ B x, ProofEq@{b e} (s B x) (r B x))
  : ProofEq@{b e} (proof_subst p s) (proof_subst q r).
Proof.
  apply reflect_eq. rewrite !decode_subst.
  apply subst_tm_proper.
  - exact (decode_eq h).
  - intros B x. exact (decode_eq (k B x)).
Qed.
