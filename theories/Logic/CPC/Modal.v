From Cats.Logic.CPC Require Export Core.
From Cats.Logic.Modal Require Export Core.
From Stdlib Require Lists.List.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope modal_scope.

(** * The Box-Free Fragment of K

    The classical embedding leaves atoms and implications
    unboxed. Unlike the Gödel translation it works in K itself.
    Both directions transform proofs without deciding equality
    of atoms or searching for models. *)

(** * K 的无框片段

    经典嵌入不给原子和蕴含加框，与哥德尔翻译不同，在 K 中
    就成立。两个方向都直接变换推导，无须判定原子相等或搜索模型。 *)

Fixpoint box_free {V : Type} (A : Formula V)
  : ModalFormula V
  := match A with
     | atom p => m_atom p
     | ⊤ᵢ => ¬ₘ ⊥ₘ
     | ⊥ᵢ => ⊥ₘ
     | B ∧ᵢ C => box_free B ∧ₘ box_free C
     | B ∨ᵢ C => box_free B ∨ₘ box_free C
     | B ⇒ᵢ C => box_free B ⇒ₘ box_free C
     end.

Definition box_free_context {V : Type}
  := List.map (@box_free V).

(** ** Preservation in Every Extension

    Conjunction and disjunction are defined using implication
    and falsity. Classical case analysis recovers the two
    projections and disjunction elimination. *)

(** ** 任意扩张中的保持性

    合取和析取由蕴含与假定义。通过经典分类讨论可以恢复
    合取的两个投影和析取消去。 *)

Section Preservation.
Context {V : Type} {s : ModalSystem}.

Definition m_weaken {Γ : list (ModalFormula V)} {A B}
    (p : Γ ⊢[s] A)
  : B :: Γ ⊢[s] A
  := m_rename p (B :: Γ) (λ _ i, inr i).

Definition box_free_preserves {Γ : list (Formula V)} {A}
    (p : Γ ⊢ᶜ A)
  : box_free_context Γ ⊢[s] box_free A.
Proof.
  induction p.
  - apply m_hyp. induction Γ as [|B Γ ih].
    + destruct h.
    + destruct h as [e|i].
      * destruct e. left. exact here.
      * right. exact (ih i).
  - exact (m_intro m_newest).
  - exact (m_absurd IHp).
  - apply m_intro.
    exact (m_mp (m_mp m_newest (m_weaken IHp1)) (m_weaken IHp2)).
  - refine (m_cases m_newest (m_absurd (m_mp (m_weaken IHp) _))).
    do 2 apply m_intro.
    exact (m_mp (m_weaken (m_weaken m_newest)) (m_weaken m_newest)).
  - refine (m_cases m_newest (m_absurd (m_mp (m_weaken IHp) _))).
    do 2 apply m_intro.
    exact (m_mp (m_weaken (m_weaken m_newest)) m_newest).
  - exact (m_intro (m_absurd (m_mp m_newest (m_weaken IHp)))).
  - exact (m_intro (m_weaken IHp)).
  - refine (m_cases (A := box_free A) IHp2 _).
    exact (m_mp (m_weaken (m_intro IHp3))
      (m_mp (m_weaken IHp1) m_newest)).
  - exact (m_intro IHp).
  - exact (m_mp IHp1 IHp2).
  - destruct l. do 2 apply m_intro.
    exact (m_mp (m_weaken m_newest) m_newest).
Defined.

End Preservation.

(** ** Erasing Boxes

    Interpret box as the identity. The lift rule becomes
    simultaneous substitution. K has no extra axiom schemes
    whose erasures would need separate proofs. *)

(** ** 擦除模态框

    把框解释为恒等操作，提升规则就成为同时代入。
    K 没有需要另证擦除结果的附加公理模式。 *)

Fixpoint erase_box {V : Type} (A : ModalFormula V)
  : Formula V
  := match A with
     | m_atom p => atom p
     | ⊥ₘ => ⊥ᵢ
     | B ⇒ₘ C => erase_box B ⇒ᵢ erase_box C
     | □ₘ B => erase_box B
     end.

Definition erase_deriv {V : Type} {Γ : list (ModalFormula V)} {A}
    (p : Γ ⊢[K] A)
  : ∀ Δ, (∀ B, Hyp Γ B → (Δ ⊢ᶜ erase_box B)) →
    (Δ ⊢ᶜ erase_box A).
Proof.
  induction p as [Γ A i|Γ A p ih|Γ A B p ih|Γ A B p i q j|
    Γ A B p i q j|Γ Δ A p i q j|Γ A σ a]; intros D h.
  - exact (h _ i).
  - exact (false_e (ih _ h)).
  - apply imp_i, ih. intros C [e|k].
    + destruct e. exact newest.
    + exact (weaken (h C k)).
  - exact (imp_e (i _ h) (j _ h)).
  - refine (classical_cases (A := erase_box A) (i _ _) (j _ _)).
    all: intros C [e|k]; [destruct e; exact newest|].
    all: exact (weaken (h C k)).
  - exact (i D (λ B k, j B k D h)).
  - destruct a.
Defined.

(** The round trip expands the classical definitions of the
    connectives, so it preserves derivability in each context. *)

(** 往返翻译会展开联结词的经典定义。
    在每个上下文中，展开前后都能相互推导。 *)

Definition box_free_roundtrip {V : Type} (A : Formula V)
  : ∀ Γ, (Γ ⊢ᶜ A) ↔ (Γ ⊢ᶜ erase_box (box_free A)).
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j]; intro Γ.
  - reflexivity.
  - split; [exact (λ _, imp_i newest)|exact (λ _, truth_i)].
  - reflexivity.
  - split; intro p.
    + apply imp_i.
      exact (imp_e (imp_e newest (weaken (fst (i Γ) (and_l p))))
        (weaken (fst (j Γ) (and_r p)))).
    + apply and_i.
      * apply (snd (i Γ)), by_contradiction.
        refine (imp_e (weaken p) _). do 2 apply imp_i.
        exact (imp_e (weaken (weaken newest)) (weaken newest)).
      * apply (snd (j Γ)), by_contradiction.
        refine (imp_e (weaken p) _). do 2 apply imp_i.
        exact (imp_e (weaken (weaken newest)) newest).
  - split; intro p.
    + apply imp_i. refine (or_e (weaken p) _ _).
      * exact (false_e (imp_e (weaken newest) (fst (i _) newest))).
      * exact (fst (j _) newest).
    + refine (classical_cases (A := erase_box (box_free A)) _ _).
      * exact (or_l (snd (i _) newest)).
      * exact (or_r (snd (j _) (imp_e (weaken p) newest))).
  - split; intro p; apply imp_i.
    + exact (fst (j _) (imp_e (weaken p) (snd (i _) newest))).
    + exact (snd (j _) (imp_e (weaken p) (fst (i _) newest))).
Defined.

Definition box_free_reflects {V : Type}
    {Γ : list (Formula V)} {A}
    (p : box_free_context Γ ⊢[K] box_free A)
  : Γ ⊢ᶜ A.
Proof.
  apply (snd (box_free_roundtrip A Γ)).
  refine (erase_deriv p Γ _). clear p.
  induction Γ as [|B Γ ih]; intros C k.
  - destruct k.
  - destruct k as [e|k].
    + destruct e. exact (fst (box_free_roundtrip B _) newest).
    + exact (weaken (ih C k)).
Defined.

Definition box_free_embedding {V : Type}
    (Γ : list (Formula V)) (A : Formula V)
  : (Γ ⊢ᶜ A) ↔ (box_free_context Γ ⊢[K] box_free A)
  := (box_free_preserves, box_free_reflects).
