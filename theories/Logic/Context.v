From Cats.Logic Require Export Core.
From Cats.Set Require Export Decision Finite.

#[local]
Open Scope list_scope.

(** * Finite Contexts

    Inclusions map positions of assumptions. Repeated formulas
    do not require proof irrelevance or a choice of ordering. *)

(** * 有限上下文

    包含映射将假设的位置送到另一上下文中的位置。重复的公式
    不要求证明无关性，也无须指定排序。 *)

Section Positions.
Context {F : Type}.

Definition context_incl (Γ Δ : list F)
  := ∀ A, Hyp Γ A → Hyp Δ A.

Definition hyp_left (Γ Δ : list F)
  : context_incl Γ (Γ ++ Δ).
Proof.
  induction Γ as [|B Γ ih]; intros A i.
  - destruct i.
  - destruct i as [e|i].
    + left. exact e.
    + right. exact (ih A i).
Defined.

Definition hyp_right (Γ Δ : list F)
  : context_incl Δ (Γ ++ Δ).
Proof.
  induction Γ as [|B Γ ih]; intros A i.
  - exact i.
  - right. exact (ih A i).
Defined.

Definition hyp_split (Γ Δ : list F)
  : ∀ A, Hyp (Γ ++ Δ) A → Hyp Γ A ∨ Hyp Δ A.
Proof.
  induction Γ as [|B Γ ih]; intros A i.
  - right. exact i.
  - destruct i as [e|i].
    + left. left. exact e.
    + destruct (ih A i) as [p|p].
      * left. right. exact p.
      * right. exact p.
Defined.

Definition hyp_decision (eqF : ∀ x y : F, Decision (x = y))
    (Γ : list F) (A : F)
  : Decision (Hyp Γ A).
Proof.
  induction Γ as [|B Γ ih].
  - right. intros [].
  - destruct (eqF B A) as [e|n].
    + destruct e. left. left. exact here.
    + destruct ih as [i|k].
      * left. right. exact i.
      * right. intros [e|i].
        -- destruct e. exact (n eq_refl).
        -- exact (k i).
Defined.

(** Decide a predicate at every position. This covers both
    inclusion and simultaneous satisfaction of hypotheses. *)

(** 逐位置判定谓词。包含关系和上下文满足性都可如此判定。 *)

Definition hyp_all_decision (P : F → Type)
    (test : ∀ A, Decision (P A)) (Γ : list F)
  : Decision (∀ A, Hyp Γ A → P A).
Proof.
  induction Γ as [|A Γ ih].
  - left. intros B [].
  - destruct (test A) as [p|n].
    + destruct ih as [h|k].
      * left. intros B [e|i].
        -- destruct e. exact p.
        -- exact (h B i).
      * right. exact (λ h, k (λ B i, h B (inr i))).
    + right. exact (λ h, n (h A (inl here))).
Defined.

Definition inclusion_decision (eqF : ∀ x y : F, Decision (x = y))
    (Γ Δ : list F)
  : Decision (context_incl Γ Δ)
  := hyp_all_decision (Hyp Δ) (hyp_decision eqF Δ) Γ.

End Positions.

(** ** A Decreasing Bound

    The reserve lists formulas still available for extension.
    Remove just the selected occurrence. Duplicates do not
    affect termination or require a cardinality argument. *)

(** ** 严格递减的界

    备用列表记录可用于扩张的公式。只需移除被选中的那一次出现。
    重复项不影响终止性，也无须计算集合的基数。 *)

Definition take_position {F : Type} (R : list F) (B : F)
  : Hyp R B → ∃ T, length R = S (length T) ∧
    context_incl R (B :: T).
Proof.
  induction R as [|D R ih]; intro i.
  - destruct i.
  - destruct i as [e|i].
    + destruct e. exists R. exact (eq_refl, (λ _ h, h)).
    + destruct (ih i) as [T [l j]].
      exists (D :: T). split; [exact (f_equal S l)|].
      intros E [e|k].
      * exact (inr (inl e)).
      * destruct (j E k) as [h|h].
        -- exact (inl h).
        -- exact (inr (inr h)).
Defined.

(** ** Enumerating Positions

    Every occurrence gives a finite index and conversely.
    A label may have several indices. *)

(** ** 枚举位置

    每次出现都给出一个有限指标，反之亦然。一个标签可以有
    多个指标。 *)

Section Indexing.
Context {F : Type}.

Definition label_at (W : list F)
  : Fin (length W) → F.
Proof.
  induction W as [|x W ih]; intro i.
  - destruct i.
  - destruct i as [[]|j]; [exact x|exact (ih j)].
Defined.

Definition label_in (W : list F)
  : ∀ i, Hyp W (label_at W i).
Proof.
  induction W as [|x W ih]; intro i.
  - destruct i.
  - destruct i as [[]|j]; [left; exact here|right; exact (ih j)].
Defined.

Definition label_index (W : list F) (x : F)
  : Hyp W x → ∃ i, label_at W i = x.
Proof.
  induction W as [|y W ih]; intro k.
  - destruct k.
  - destruct k as [e|k].
    + destruct e. exists fin_first. reflexivity.
    + destruct (ih k) as [j p]. exists (fin_next j). exact p.
Defined.

End Indexing.
