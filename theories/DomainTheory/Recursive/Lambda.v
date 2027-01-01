From Cats.DomainTheory.Recursive Require Export
  Infinity.

#[local]
Open Scope order_scope.

(** * Untyped Lambda Terms

    A binder adds one variable. [None] denotes the new variable,
    and [Some] shifts an old variable under the binder. This
    representation makes renaming and substitution total. *)

(** * 无类型 λ 项

    每个绑定子增加一个变量。[None] 表示新变量，[Some] 将原有
    变量移入绑定子之下。这样重命名与代换都是全函数。 *)

Inductive LambdaTerm (V : Type) : Type :=
| lam_var : V → LambdaTerm V
| lam_app : LambdaTerm V → LambdaTerm V → LambdaTerm V
| lam_abs : LambdaTerm (option V) → LambdaTerm V.

Arguments lam_var {_} _.
Arguments lam_app {_} _ _.
Arguments lam_abs {_} _.

Definition under_binder {V W : Type} (f : V → W)
  : option V → option W
  := λ x, match x with None => None | Some v => Some (f v) end.

Fixpoint lam_rename {V W : Type} (t : LambdaTerm V) (f : V → W)
  : LambdaTerm W
  := match t with
     | lam_var v => lam_var (f v)
     | lam_app a b => lam_app (lam_rename a f) (lam_rename b f)
     | lam_abs a => lam_abs (lam_rename a (under_binder f))
     end.

Definition lift_subst {V W : Type} (σ : V → LambdaTerm W)
  : option V → LambdaTerm (option W)
  := λ x, match x with
          | None => lam_var None
          | Some v => lam_rename (σ v) Some
          end.

Fixpoint lam_subst {V W : Type} (t : LambdaTerm V)
    (σ : V → LambdaTerm W)
  : LambdaTerm W
  := match t with
     | lam_var v => σ v
     | lam_app a b => lam_app (lam_subst a σ) (lam_subst b σ)
     | lam_abs a => lam_abs (lam_subst a (lift_subst σ))
     end.

Definition subst_head {V : Type} (t : LambdaTerm V)
  : option V → LambdaTerm V
  := λ x, match x with None => t | Some v => lam_var v end.

(** ** A Model in a Self-Function Domain

    Environments consist of continuous maps from a varying
    context. Abstraction extends the context by one product
    factor and curries the resulting map. *)

(** ** 自函数域中的模型

    环境由从可变上下文出发的连续映射组成。抽象给上下文
    增添一个积因子，再对所得映射作柯里化。 *)

Section Model.
Universes u i.
Constraint i < u.
Context {D : DCPO@{u u u i}} (r : D ≅[DCPOCat] ScottExp D D).

Definition unfold_map
  : ScottMap D (ScottExp D D)
  := r.1.

Definition fold_map
  : ScottMap (ScottExp D D) D
  := r.2.1.

Definition extend_env {V : Type} {G : DCPO@{u u u i}}
    (ρ : V → ScottMap G D)
  : option V → ScottMap (DProd G D) D
  := λ x, match x with
          | None => ScottSnd G D
          | Some v => ScottComp (ρ v) (ScottFst G D)
          end.

Fixpoint denote {V : Type} (t : LambdaTerm V)
    {G : DCPO@{u u u i}} (ρ : V → ScottMap G D)
  : ScottMap G D
  := match t with
     | lam_var v => ρ v
     | lam_app a b => ScottComp ScottEval
         (ScottPair (ScottComp unfold_map (denote a ρ)) (denote b ρ))
     | lam_abs a => ScottComp fold_map
         (ScottCurry (denote a (extend_env ρ)))
     end.

Lemma unfold_fold (f : ScottExp D D) (x : D)
  : unfold_map (fold_map f) x ≈S f x.
Proof. exact (ScottExp_at _ _ (snd r.2.2 f) x). Qed.

Lemma fold_unfold (x : D)
  : fold_map (unfold_map x) ≈S x.
Proof. exact (fst r.2.2 x). Qed.

Lemma apply_equiv (x y a b : D) (h : x ≈S y) (k : a ≈S b)
  : unfold_map x a ≈S unfold_map y b.
Proof.
  transitivity (unfold_map y a).
  - exact (ScottExp_at _ _ (scott_proper unfold_map _ _ h) a).
  - exact (scott_proper (unfold_map y) _ _ k).
Qed.

(** Renaming and simultaneous substitution commute with
    interpretation, even between different context domains. *)

(** 即使两侧的上下文域不同，解释仍与重命名和同时代换交换。 *)

Lemma denote_rename {V : Type} (t : LambdaTerm V)
    {W : Type} (f : V → W) {G H : DCPO@{u u u i}}
    (ρ : V → ScottMap G D) (σ : W → ScottMap H D)
    (x : G) (y : H) (h : ∀ v, ρ v x ≈S σ (f v) y)
  : denote t ρ x ≈S denote (lam_rename t f) σ y.
Proof.
  revert W f G H ρ σ x y h.
  induction t; intros W f G H ρ σ x y h.
  - apply h.
  - apply apply_equiv; [apply IHt1|apply IHt2]; exact h.
  - apply (scott_proper fold_map). apply ScottExp_ext. intro z.
    exact (IHt _ (under_binder f) _ _ (extend_env ρ) (extend_env σ)
      (x, z) (y, z) (λ v, match v with
                          | Some a => h a
                          | None => reflexivity z
                          end)).
Qed.

Lemma denote_subst {V : Type} (t : LambdaTerm V)
    {W : Type} (f : V → LambdaTerm W) {G H : DCPO@{u u u i}}
    (ρ : V → ScottMap G D) (σ : W → ScottMap H D)
    (x : G) (y : H) (h : ∀ v, ρ v x ≈S denote (f v) σ y)
  : denote t ρ x ≈S denote (lam_subst t f) σ y.
Proof.
  revert W f G H ρ σ x y h.
  induction t; intros W f G H ρ σ x y h.
  - apply h.
  - apply apply_equiv; [apply IHt1|apply IHt2]; exact h.
  - apply (scott_proper fold_map). apply ScottExp_ext. intro z.
    refine (IHt _ (lift_subst f) _ _ (extend_env ρ) (extend_env σ)
      (x, z) (y, z) _).
    intros [v|]; [|reflexivity]. transitivity (denote (f v) σ y).
    + apply h.
    + exact (denote_rename (f v) Some σ (extend_env σ) y (y, z)
        (λ _, reflexivity _)).
Qed.

(** The two inverse laws give beta and eta respectively. *)

(** 两个方向的互逆律分别给出 β 律与 η 律。 *)

Lemma denote_abs {V : Type} (t : LambdaTerm (option V))
    {G : DCPO@{u u u i}} (ρ : V → ScottMap G D) (x : G) (y : D)
  : unfold_map (denote (lam_abs t) ρ x) y
    ≈S denote t (extend_env ρ) (x, y).
Proof.
  exact (unfold_fold (ScottCurry (denote t (extend_env ρ)) x) y).
Qed.

Lemma denote_beta {V : Type} (t : LambdaTerm (option V))
    (a : LambdaTerm V) {G : DCPO@{u u u i}}
    (ρ : V → ScottMap G D) (x : G)
  : denote (lam_app (lam_abs t) a) ρ x
    ≈S denote (lam_subst t (subst_head a)) ρ x.
Proof.
  transitivity (denote t (extend_env ρ) (x, denote a ρ x)).
  - apply denote_abs.
  - apply denote_subst. intros [v|]; reflexivity.
Qed.

Lemma denote_eta {V : Type} (t : LambdaTerm V)
    {G : DCPO@{u u u i}} (ρ : V → ScottMap G D) (x : G)
  : denote (lam_abs (lam_app (lam_rename t Some) (lam_var None))) ρ x
    ≈S denote t ρ x.
Proof.
  transitivity (fold_map (unfold_map (denote t ρ x))).
  - apply (scott_proper fold_map). apply ScottExp_ext. intro y.
    apply apply_equiv; [|reflexivity].
    symmetry. exact (denote_rename t Some ρ (extend_env ρ) x (x, y)
      (λ _, reflexivity _)).
  - apply fold_unfold.
Qed.

(** Church booleans are closed terms. Applying them twice
    recovers the chosen argument. *)

(** 丘奇布尔值是闭项。两次应用后得到选定的自变量。 *)

Definition church (p : bool)
  : LambdaTerm Empty_set
  := lam_abs (lam_abs (lam_var (if p then Some None else None))).

Definition closed_value (t : LambdaTerm Empty_set)
  : D
  := denote t (G := UnitDCPO) (λ v, match v with end) tt.

Lemma church_select (p : bool) (x y : D)
  : unfold_map (unfold_map (closed_value (church p)) x) y
    ≈S (if p then x else y).
Proof.
  unfold closed_value, church.
  refine (transitivity (apply_equiv _ _ _ _
    (denote_abs _ _ _ x) (reflexivity y)) _).
  destruct p; apply denote_abs.
Qed.

Lemma church_distinct (x y : D) (h : x ≈S y → Empty_set)
  : closed_value (church true) ≈S closed_value (church false)
    → Empty_set.
Proof.
  intro e. apply h.
  transitivity
    (unfold_map (unfold_map (closed_value (church true)) x) y).
  - symmetry. apply (church_select true x y).
  - transitivity
      (unfold_map (unfold_map (closed_value (church false)) x) y).
    + apply apply_equiv; [apply apply_equiv|];
        assumption || reflexivity.
    + apply (church_select false x y).
Qed.

End Model.
