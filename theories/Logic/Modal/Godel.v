From Cats.Logic.Modal Require Export Completeness.
From Cats.Logic.IPC Require Export Countermodel.

#[local]
Open Scope list_scope.
#[local]
Open Scope order_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope modal_scope.

(** * Gödel Translation

    Box atoms to make their truth persistent. Box the
    material implication to quantify over future worlds.
    The translated context is used at the current world. *)

(** * 哥德尔翻译

    在原子前加框使真值持久，在实质蕴含前加框以量化所有未来
    世界。翻译后的前提在当前世界使用。 *)

Fixpoint godel {V : Type} (A : Formula V)
  : ModalFormula V
  := match A with
     | atom p => □ₘ m_atom p
     | ⊤ᵢ => ¬ₘ ⊥ₘ
     | ⊥ᵢ => ⊥ₘ
     | B ∧ᵢ C => godel B ∧ₘ godel C
     | B ∨ᵢ C => godel B ∨ₘ godel C
     | B ⇒ᵢ C => □ₘ (godel B ⇒ₘ godel C)
     end.

Fixpoint godel_context {V : Type} (Γ : list (Formula V))
  : list (ModalFormula V)
  := match Γ with
     | nil => nil
     | A :: Δ => godel A :: godel_context Δ
     end.

(** ** Decoding Classical Connectives

    A decision for the left operand already suffices to
    recover a tagged disjunction. Recovering a pair uses
    decisions for both operands. *)

(** ** 解码经典联结词

    恢复带标记的析取只需判定左支。恢复有序对则要判定两支。 *)

Section Connectives.
Context {P Q U W : Type} (i : P ↔ U) (j : Q ↔ W)
  (d : Decision U).

Definition decode_and (e : Decision W)
  : (P ∧ Q) ↔ (¬ (U → W → Empty_set)).
Proof.
  split.
  - intros [a b] h. exact (h (fst i a) (fst j b)).
  - intro h. destruct d as [a|n].
    + destruct e as [b|n].
      * exact (snd i a, snd j b).
      * destruct (h (λ _, n)).
    + destruct (h (λ a _, n a)).
Defined.

Definition decode_or
  : (P ∨ Q) ↔ (¬ U → W).
Proof.
  split.
  - intros [a|b] n.
    + destruct (n (fst i a)).
    + exact (fst j b).
  - intro h. destruct d as [a|n].
    + left. exact (snd i a).
    + right. exact (snd j (h n)).
Defined.

End Connectives.

(** ** Pointwise Comparison

    The IPC valuation is the box of the modal valuation.
    Decisions are used to decode classical conjunction and
    disjunction into actual pairs and tagged alternatives. *)

(** ** 逐点比较

    IPC 赋值由模态赋值加框得到。借助判定，将经典合取和析取
    解码为实际的有序对和带标记的选择。 *)

Section Comparison.
Context {P : Preorder} {V : Type}
  (v : V → UpperSet P) (w : V → P → Type)
  (atomic : ∀ p x, v p x ↔ (∀ y, x ≤ y → w p y)).
Let E := modal_eval w (box (PreorderFrame P)).
Context (dec : ∀ A x, Decision (E A x)).

Definition godel_truth (A : Formula V)
  : ∀ x, kripke v A x ↔ E (godel A) x.
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j]; intro x.
  - exact (atomic p x).
  - split; [exact (λ _ a, a)|exact (λ _, tt)].
  - split; intros [].
  - exact (decode_and (i x) (j x)
      (dec (godel A) x) (dec (godel B) x)).
  - exact (decode_or (i x) (j x) (dec (godel A) x)).
  - split; intros h y r a.
    + exact (fst (j y) (h y r (snd (i y) a))).
    + exact (snd (j y) (h y r (fst (i y) a))).
Defined.

Definition godel_assumptions (Γ : list (Formula V)) (x : P)
  : (∀ A, Hyp Γ A → kripke v A x) ↔
    (∀ B, Hyp (godel_context Γ) B → E B x).
Proof.
  induction Γ as [|A Γ ih].
  - split; intros _ B [].
  - split; intros h B [e|k].
    + destruct e. exact (fst (godel_truth A x) (h A (inl here))).
    + exact (fst ih (λ C i, h C (inr i)) B k).
    + destruct e. exact (snd (godel_truth A x) (h _ (inl here))).
    + exact (snd ih (λ C i, h C (inr i)) B k).
Defined.

End Comparison.

(** ** S4 Worlds as an IPC Model

    On the preorder of worlds, one application of box
    makes every atomic valuation persistent. *)

(** ** 将 S4 世界解释为 IPC 模型

    在世界的预序上，对原子赋值应用一次框就得到上集。 *)

Definition BoxedValuation {V : Type} (M : KripkeModel V)
    `{!IsModalFrame S4 M} (p : V)
  : UpperSet (S4Preorder (S4ModelFrame M)).
Proof.
  refine (MakeUpperSet (S4Preorder (S4ModelFrame M))
    (modal_forces M (□ₘ m_atom p)) {|upper_closed := _|}).
  intros x y i b z j.
  exact (b z (@access_trans (S4ModelFrame M) _ _ x y z i j)).
Defined.

(** ** From IPC Countermodels to S4

    A persistent atom agrees with its own box. Thus the finite
    countermodel returned by IPC search keeps its valuation. *)

(** ** 从 IPC 反模型到 S4

    持久原子与其自身加框等价。因此 IPC 搜索返回的有限反模型
    可以保留原赋值。 *)

Definition LabelModalModel {V : Type}
    (d : ∀ p q : V, Decision (p = q))
    (W : list (list (Formula V)))
  : FiniteModalModel S4 V.
Proof.
  refine (FiniteModalModelOfKripkeModel S4 V
    (UpperModel (LabelValuation W))
    (PreorderFrame_IsModalFrame (LabelPoset W))
    (LabelPoset_HasFiniteCover W) _ _).
  - constructor. intros i j. exact (inclusion_decision
      (formula_decision d) (label_at W i) (label_at W j)).
  - constructor. intros p i. exact (hyp_decision
      (formula_decision d) (label_at W i) (atom p)).
Defined.

Definition persistent_box {P : Preorder} (U : UpperSet P) (x : P)
  : U x ↔ (∀ y, x ≤ y → U y)
  := ((λ a y i, upper_closed x y i a), λ h, h x (reflexivity x)).

(** ** Preservation and Reflection of Derivability

    For preservation use finite S4 completeness. For reflection
    use IPC search and transfer its negative answer to S4. *)

(** ** 可导性的保持与反映

    保持性使用 S4 的有限完备性。反映性使用 IPC 搜索，将其
    否定答案转为 S4 反模型。 *)

Section Embedding.
Context {V : Type} (d : ∀ p q : V, Decision (p = q))
  (Γ : list (Formula V)) (A : Formula V).

Definition godel_preserves (p : Γ ⊢ᵢ A)
  : godel_context Γ ⊢[S4] godel A.
Proof.
  apply (finite_modal_complete d S4).
  intros [M x] h.
  pose (v := BoxedValuation M).
  pose (w := @holds V M _).
  assert (e : ∀ p x, v p x ↔ (∀ y, x ≤ y → w p y)).
  { intros q y. reflexivity. }
  apply (fst (godel_truth v w e (modal_decision M) A x)).
  apply (kripke_deriv v p x).
  exact (snd (godel_assumptions v w e (modal_decision M) Γ x) h).
Defined.

Definition godel_reflects (p : godel_context Γ ⊢[S4] godel A)
  : Γ ⊢ᵢ A.
Proof.
  destruct (proof_or_countermodel d Γ A) as [q|[W [x [h n]]]].
  - exact q.
  - pose (M := LabelModalModel d W).
    pose (v := LabelValuation W).
    pose (w := @holds V M _).
    pose (e := λ a, persistent_box (v a)).
    pose (t := godel_assumptions v w e (modal_decision M) Γ x).
    destruct (n (snd (godel_truth v w e (modal_decision M) A x)
      (finite_modal_sound _ _ p (M; x) (fst t h)))).
Defined.

Definition godel_embedding
  : (Γ ⊢ᵢ A) ↔ (godel_context Γ ⊢[S4] godel A)
  := (godel_preserves, godel_reflects).

End Embedding.
