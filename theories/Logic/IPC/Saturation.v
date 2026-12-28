From Cats.Logic.IPC Require Export Subformula.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope list_scope.

(** * Finite Saturated Families

    Each world carries a list of formulas. Accessibility is
    inclusion of these lists. A missing implication needs an
    actual extension witnessing its failure. *)

(** * 有限饱和族

    每个世界标有一列公式，可达关系就是列表的包含关系。
    缺少蕴含式时，必须给出一个实际的扩张来见证它不成立。 *)

Section Saturation.
Context {V : Type}.
Let C := list (Formula V).

Definition separates (W : list C) (Γ : C) (A : Formula V)
  := ∃ Δ, Hyp W Δ ∧ context_incl Γ Δ ∧ ¬ Hyp Δ A.

Definition clause (W : list C) (Γ : C) (A : Formula V)
  : Type
  := match A with
     | atom _ => unit
     | ⊤ᵢ => Hyp Γ ⊤ᵢ
     | ⊥ᵢ => ¬ Hyp Γ ⊥ᵢ
     | B ∧ᵢ D => Hyp Γ A ↔ (Hyp Γ B ∧ Hyp Γ D)
     | B ∨ᵢ D => Hyp Γ A ↔ (Hyp Γ B ∨ Hyp Γ D)
     | B ⇒ᵢ D =>
         (Hyp Γ A → Hyp Γ B → Hyp Γ D) ∧
         (Hyp Γ A ∨ separates W (B :: Γ) D)
     end.

Definition saturated (L : C) (W : list C)
  := ∀ Γ, Hyp W Γ → ∀ A, Hyp L A → clause W Γ A.

(** A union retains all witnesses. Newly accessible worlds
    respect positive implications by inclusion and modus
    ponens at those worlds. *)

(** 取并保留所有见证。蕴含式随包含关系传到新增的可达世界，
    再在该世界应用分离规则。 *)

Definition clause_mono {W Z : list C} (i : context_incl W Z)
    {Γ : C} {A : Formula V} (h : clause W Γ A)
  : clause Z Γ A.
Proof.
  destruct A; try exact h.
  destruct h as [p [q|[Δ [j k]]]].
  - exact (p, inl q).
  - exact (p, inr (Δ; (i Δ j, k))).
Defined.

Definition saturated_app {L : C} {W Z : list C}
    (p : saturated L W) (q : saturated L Z)
  : saturated L (W ++ Z).
Proof.
  intros Γ i A j. destruct (hyp_split _ _ _ i) as [k|k].
  - exact (clause_mono (hyp_left W Z) (p Γ k A j)).
  - exact (clause_mono (hyp_right W Z) (q Γ k A j)).
Defined.

Definition incl_cons {W Z : list C} (Γ : C)
    (i : context_incl W Z)
  : context_incl (Γ :: W) (Γ :: Z).
Proof.
  intros Δ [e|j]; [left|right]; [exact e|exact (i Δ j)].
Defined.

(** ** Proof Search at a World

    At every recursive call a previously missing formula
    from the fixed language fragment enters the context.
    A successful search returns natural deduction directly. *)

(** ** 单个世界上的证明搜索

    每次递归都从固定的公式片段中向上下文加入一个此前缺失的
    公式。搜索成功时直接返回自然演绎树。 *)

Context (L : C).

Definition search_result (Γ : C) (A : Formula V)
  := (Γ ⊢ᵢ A) ∨ (∃ W, saturated L W ∧ separates W Γ A).

Definition search_step (Γ : C)
  := ∀ B, Hyp L B → (¬ Hyp Γ B) →
    ∀ A, Hyp L A → search_result (B :: Γ) A.

Context (Γ : C) (A : Formula V) (a : Hyp L A)
  (step : search_step Γ).

Definition discharge {B : Formula V} (d : Γ ⊢ᵢ B)
    (q : B :: Γ ⊢ᵢ A)
  : Γ ⊢ᵢ A
  := imp_e (imp_i q) d.

Definition restrict_failure {B : Formula V} {W : list C}
    (h : saturated L W) (c : separates W (B :: Γ) A)
  : search_result Γ A.
Proof.
  destruct c as [Δ [i [j n]]].
  right. exists W. split; [exact h|].
  exists Δ. exact (i, ((λ D k, j D (inr k)), n)).
Defined.

(** Add a derivable formula. Discharge it if the recursive
    call proves the goal. Otherwise its countermodel already
    satisfies the smaller context. *)

(** 加入可推导的公式。若递归得到目标的推导，就消去新假设；
    否则返回的反模型已经满足原有的上下文。 *)

Definition add_derived {B : Formula V}
    (b : Hyp L B) (n : ¬ Hyp Γ B) (d : Γ ⊢ᵢ B)
  : search_result Γ A.
Proof.
  destruct (step B b n A a) as [q|[W [h c]]].
  - left. exact (discharge d q).
  - exact (restrict_failure h c).
Defined.

(** A disjunction in the label requires a choice. Two proofs
    combine by elimination. Either failing branch suffices. *)

(** 标签中的析取要求作出选择。两个分支的推导用析取消去合并，
    任一分支的反模型都已足够。 *)

Definition split_disjunction {B D : Formula V}
    (b : Hyp L B) (d : Hyp L D)
    (n : ¬ Hyp Γ B) (m : ¬ Hyp Γ D) (p : Hyp Γ (B ∨ᵢ D))
  : search_result Γ A.
Proof.
  destruct (step B b n A a) as [q|[W [h c]]].
  - destruct (step D d m A a) as [r|[Z [k t]]].
    + left. exact (or_e (hyp p) q r).
    + exact (restrict_failure k t).
  - exact (restrict_failure h c).
Defined.

Context (test : ∀ B, Decision (Hyp Γ B)).

(** Either settle the original sequent, or justify one
    clause at the root using a finite family of extensions. *)

(** 或者解决原相继式，或者用有限个扩张在根处验证一个子式。 *)

Definition clause_result (B : Formula V)
  := search_result Γ A ∨
    (∃ W, saturated L W ∧ clause (Γ :: W) Γ B).

Definition at_root {B : Formula V} (p : clause (Γ :: nil) Γ B)
  : clause_result B.
Proof. right. exists nil. split; [intros Δ []|exact p]. Defined.

(** A missing implication can fail here or in a new world.
    If the consequent is derivable with the extra premise,
    implication introduction gives a new fact at the root. *)

(** 缺失的蕴含式可以在本世界失败，也可以在新世界失败。
    若加入前件后能推导后件，蕴含引入就在根处给出新事实。 *)

Definition check_implication {B D : Formula V}
    (b : Hyp L (B ⇒ᵢ D)) (i : Hyp L B) (j : Hyp L D)
  : clause_result (B ⇒ᵢ D).
Proof.
  destruct (test (B ⇒ᵢ D)) as [p|n].
  - destruct (test B) as [q|k].
    + destruct (test D) as [r|m].
      * apply at_root. exact ((λ _ _, r), inl p).
      * left. exact (add_derived j m (imp_e (hyp p) (hyp q))).
    + apply at_root. split; [intros _ t; destruct (k t)|].
      left. exact p.
  - destruct (test D) as [r|m].
    + left. exact (add_derived b n (imp_i (weaken (hyp r)))).
    + destruct (test B) as [q|k].
      * apply at_root. split; [intro t; destruct (n t)|].
        right. exists Γ. split; [left; exact here|].
        split; [|exact m]. intros E [e|u].
        -- destruct e. exact q.
        -- exact u.
      * destruct (step B i k D j) as [r|[W [h c]]].
        -- left. exact (add_derived b n (imp_i r)).
        -- right. exists W. split; [exact h|].
           split; [intro t; destruct (n t)|].
           right. destruct c as [Δ [u t]].
           exists Δ. exact (inr u, t).
Defined.

Definition check_clause (B : Formula V) (b : Hyp L B)
    (parts : constituents L B)
  : clause_result B.
Proof.
  destruct B as [p| | |B D|B D|B D].
  - apply at_root. exact tt.
  - destruct (test ⊤ᵢ) as [t|n].
    + apply at_root. exact t.
    + left. exact (add_derived b n truth_i).
  - destruct (test ⊥ᵢ) as [t|n].
    + left. left. exact (false_e (hyp t)).
    + apply at_root. exact n.
  - destruct parts as [i j]. destruct (test (B ∧ᵢ D)) as [p|n].
    + destruct (test B) as [q|k].
      * destruct (test D) as [r|m].
        -- apply at_root. exact ((λ _, (q, r)), (λ _, p)).
        -- left. exact (add_derived j m (and_r (hyp p))).
      * left. exact (add_derived i k (and_l (hyp p))).
    + destruct (test B) as [q|k].
      * destruct (test D) as [r|m].
        -- left. exact (add_derived b n (and_i (hyp q) (hyp r))).
        -- apply at_root. split.
           ++ intro t. destruct (n t).
           ++ intros [_ t]. destruct (m t).
      * apply at_root. split.
        -- intro t. destruct (n t).
        -- intros [t _]. destruct (k t).
  - destruct parts as [i j]. destruct (test (B ∨ᵢ D)) as [p|n].
    + destruct (test B) as [q|k].
      * apply at_root. exact ((λ _, inl q), (λ _, p)).
      * destruct (test D) as [r|m].
        -- apply at_root. exact ((λ _, inr r), (λ _, p)).
        -- left. exact (split_disjunction i j k m p).
    + destruct (test B) as [q|k].
      * left. exact (add_derived b n (or_l (hyp q))).
      * destruct (test D) as [r|m].
        -- left. exact (add_derived b n (or_r (hyp r))).
        -- apply at_root. split.
           ++ intro t. destruct (n t).
           ++ intros [t|t]; [destruct (k t)|destruct (m t)].
  - exact (check_implication b (fst parts) (snd parts)).
Defined.

End Saturation.

(** ** Collecting the Successors

    Each clause supplies its own witnesses. Join these
    families, then add the current world. A refuted goal
    remains absent at that world. *)

(** ** 汇集后继

    各个子式独立提供见证。合并这些族后再加入当前世界，
    它仍然不包含被反驳的目标。 *)

Section Collection.
Context {V : Type} (L : list (Formula V)) (cl : subformula_closed L)
  (Γ : list (Formula V)) (A : Formula V) (a : Hyp L A)
  (step : search_step L Γ) (test : ∀ B, Decision (Hyp Γ B)).

Definition collect (K : list (Formula V))
  : context_incl K L → search_result L Γ A ∨
    (∃ W, saturated L W ∧
      (∀ B, Hyp K B → clause (Γ :: W) Γ B)).
Proof.
  induction K as [|B K ih]; intro i.
  - right. exists nil. split; intros D [].
  - pose (b := i B (inl here)).
    destruct (check_clause L Γ A a step test B b (cl B b))
      as [r|[W [p h]]].
    + left. exact r.
    + destruct (ih (λ D k, i D (inr k))) as [r|[Z [q g]]].
      * left. exact r.
      * right. exists (W ++ Z). split; [exact (saturated_app p q)|].
        intros D [e|k].
        -- destruct e. exact (clause_mono
             (incl_cons Γ (hyp_left W Z)) h).
        -- exact (clause_mono (incl_cons Γ (hyp_right W Z)) (g D k)).
Defined.

Definition search_world
  : search_result L Γ A.
Proof.
  destruct (test A) as [i|n].
  - left. exact (hyp i).
  - destruct (collect L (λ _ i, i)) as [r|[W [h g]]].
    + exact r.
    + right. exists (Γ :: W). split.
      * intros Δ [e|k] B b.
        -- destruct e. exact (g B b).
        -- exact (clause_mono (Z := Γ :: W) (λ _ j, inr j)
             (h Δ k B b)).
      * exists Γ. exact (inl here, ((λ _ i, i), n)).
Defined.

End Collection.

(** ** Termination

    The reserve [R] and current context cover [L]. After
    adjoining a missing formula we can remove its position
    from [R]. Recursion decreases the length of this reserve. *)

(** ** 终止性

    备用列表 [R] 与当前上下文一起覆盖 [L]。加入缺失的公式后，
    从 [R] 中移除它的位置，递归时备用列表的长度严格递减。 *)

Section Search.
Context {V : Type} (d : ∀ p q : V, Decision (p = q))
  (L : list (Formula V)) (cl : subformula_closed L).

Definition search_bound (n : nat)
  : ∀ R, length R = n → ∀ Γ,
    (∀ B, Hyp L B → Hyp Γ B ∨ Hyp R B) →
    ∀ A, Hyp L A → search_result L Γ A.
Proof.
  induction n as [|n ih]; intros R l Γ cover A a;
    refine (search_world L cl Γ A a _
      (hyp_decision (formula_decision d) Γ));
    intros B b k D j; destruct (cover B b) as [p|i];
    try solve [destruct (k p)].
  - destruct R; [destruct i|discriminate].
  - destruct (take_position R B i) as [T [e t]].
    refine (ih T _ (B :: Γ) _ D j).
    + rewrite l in e. exact (f_equal pred (eq_sym e)).
    + intros E u. destruct (cover E u) as [p|q].
      * left. right. exact p.
      * destruct (t E q) as [p|p].
        -- left. left. exact p.
        -- right. exact p.
Defined.

End Search.

(** The length of the subformula list suffices. The caller
    supplies neither fuel nor an enumeration of models. *)

(** 子公式列表的长度已足够，调用者无须提供递归步数或模型枚举。 *)

Definition saturation_search {V : Type}
    (d : ∀ p q : V, Decision (p = q))
    (Γ : list (Formula V)) (A : Formula V)
  : search_result (subformula_closure (A :: Γ)) Γ A
  := search_bound d _ (subformula_closure_closed (A :: Γ)) _ _ eq_refl Γ
    (λ _ i, inr i) A (subformula_incl (A :: Γ) A (inl here)).
