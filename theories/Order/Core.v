From Cats.Set Require Export
  Morphism.

(** * Preorders and Posets on Setoids

    A comparison carries a witness. Specified equality gives comparisons
    in both directions. A poset also recovers equality from these two
    comparisons. *)

(** * 广集上的预序与偏序

    比较带有见证。指定相等给出双向比较，偏序还可由双向比较恢复相等。 *)

Declare Scope order_scope.
Delimit Scope order_scope with order.

(** Select one relation independently of the size of equality witnesses. *)

(** 选定一个关系，其见证的大小独立于相等见证。 *)

Minks.Mixin HasOrder (S : SetC)
  :=
  { leq : S → S → Type
  }.
Arguments leq {_ _} _ _.

Infix "≤"
  := leq
  (at level 70, no associativity)
  : order_scope.
Local Open Scope order_scope.

(** Equality supplies reflexivity and allows either endpoint to change. *)

(** 相等给出自反性，也允许替换比较的任一端点。 *)

Minks.Mixin IsPreorder (S : SetC)
  extends HasOrder S
  :=
  { leq_of_equiv (x y : S) : x ≈S y → x ≤ y
  ; leq_trans (x y z : S) : x ≤ y → y ≤ z → x ≤ z
  }.

Minks.Struct Preorder@{u p r}
  extends SetBase@{u p}
  with  hasOrder : HasOrder@{u p r},
        isPreorder : IsPreorder.

(** [x ≤[P] y] selects the relation stored in [P], even when
    another order is available on the same setoid. *)

(** [x ≤[P] y] 选取 [P] 中的关系，即使同一广集上另有其他序。 *)

Notation "x '≤[' P ']' y"
  := (@leq _ (ViewHasOrder_hasOrder P) x y)
  (at level 70, no associativity, format "x  ≤[ P ]  y")
  : order_scope.

(** Antisymmetry uses the same equality and comparisons. *)

(** 反对称性沿用同一份相等和比较。 *)

Minks.Mixin IsPoset (S : SetC)
  extends IsPreorder S
  :=
  { leq_antisym (x y : S) : x ≤ y → y ≤ x → x ≈S y
  }.

Minks.Struct Poset@{u p r}
  extends Preorder@{u p r}
  with  isPoset : IsPoset.

(** ** Derived Preorder Laws

    Fix a relation with the two preorder laws on a setoid. *)

(** ** 导出的预序定律

    固定广集上满足两条预序定律的关系。 *)

Section PreorderLaws.
Context {S : SetC} `{!HasOrder S} `{!IsPreorder S}.

(** Supply the selected comparisons to the generic relation theory. *)

(** 将选定的比较提供给一般关系理论。 *)

Global Instance leq_PreOrder : PreOrder (@leq S _)
  :=
  {|PreOrder_Reflexive x := leq_of_equiv x x (reflexivity x)
  ; PreOrder_Transitive := leq_trans
  |}.

(** Transport both endpoints by composing with equality comparisons. *)

(** 复合相等给出的比较来替换两个端点。 *)

Global Instance leq_proper
  : Proper ([≈S] ==> [≈S] ==> iffT) (@leq S _).
Proof.
  intros x x' E y y' F. split; intro Hxy.
  - transitivity x; [apply leq_of_equiv; symmetry; exact E |].
    transitivity y; [exact Hxy | apply leq_of_equiv; exact F].
  - transitivity x'; [apply leq_of_equiv; exact E |].
    transitivity y'; [exact Hxy | apply leq_of_equiv; symmetry; exact F].
Qed.

End PreorderLaws.

(** In a poset, equality is precisely mutual comparison. *)

(** 偏序中的相等恰为双向比较。 *)

Definition poset_equiv {P : Poset} (x y : P)
  : x ≈S y ↔ (x ≤ y ∧ y ≤ x).
Proof.
  split.
  - intro E. split; apply leq_of_equiv; [exact E | symmetry; exact E].
  - intros [H K]. exact (leq_antisym x y H K).
Defined.

(** ** Reversing Comparisons

    Keep the setoid and reverse only the arguments of its relation.
    Use [P^od] for the dual preorder. Use [DualPoset P] when
    the result must retain the antisymmetry witness. *)

(** ** 反转比较

    保留广集，只反转关系的两个参数。
    [P^od] 表示对偶预序。若需保留反对称性见证，
    则使用 [DualPoset P]。 *)

Section Duality.
Context {S : SetC} `{!HasOrder S}.

Definition DualOrder
  : HasOrder S
  := {|leq x y := y ≤ x|}.

Context `{!IsPreorder S}.

#[program]
Definition DualIsPreorder
  : @IsPreorder S DualOrder
  :=
  {|leq_of_equiv := _
  ; leq_trans := _
  |}.
Next Obligation. apply leq_of_equiv. symmetry. assumption. Defined.
Next Obligation. apply (leq_trans z y x); assumption. Defined.

#[program]
Definition DualIsPoset `{!IsPoset S}
  : @IsPoset S DualOrder DualIsPreorder
  := {|leq_antisym := _|}.
Next Obligation. apply leq_antisym; assumption. Qed.

End Duality.

Definition DualPreorder (P : Preorder)
  : Preorder
  := MakePreorder P DualOrder DualIsPreorder.

Notation "P '^od'"
  := (DualPreorder P)
  (at level 1, format "P '^od'")
  : order_scope.

Definition DualPoset (P : Poset)
  : Poset
  := MakePoset P DualOrder DualIsPreorder DualIsPoset.

(** ** Mutual Comparison

    Any Type-valued preorder gives a poset by choosing mutual comparison
    as equality. Keep all representatives and the original witnesses. *)

(** ** 双向比较

    对任意 Type 值预序，取双向比较为相等就得到偏序，保留所有代表和原见证。 *)

Section MutualComparison.
Context {X : Type} (R : crelation X) `{!PreOrder R}.

Program Definition MutualS : SetC
  := MakeSetC X {|set_equiv x y := R x y ∧ R y x|}.
Next Obligation.
  split.
  - intro x. split; reflexivity.
  - intros x y [h k]. exact (k,h).
  - intros x y z [h k] [s t].
    exact (transitivity h s,transitivity t k).
Defined.

Program Definition PosetOfRelation : Poset
  := MakePoset MutualS {|leq := R|}
       {|leq_of_equiv _ _ := fst
       ; leq_trans _ _ _ := transitivity
       |}
       {|leq_antisym _ _ h k := (h,k)|}.

End MutualComparison.

(** The one-point order, also a single-world frame. *)

(** 单点偏序也给出了单世界框架。 *)

Definition UnitPoset@{u +}
  : Poset@{u u u}.
Proof.
  refine (@PosetOfRelation unit (λ _ _, unit) _).
  split; [exact (λ _, tt) | exact (λ _ _ _ _ _, tt)].
Defined.

(** ** Monotone Functions

    A monotone function transports comparison witnesses. For a poset
    target this already suffices to transport specified equality. *)

(** ** 单调函数

    单调函数传递比较见证。当目标是偏序时，这已足以传递指定相等。 *)

Definition is_monotone (P Q : Preorder) (f : P → Q)
  := ∀ x y, x ≤ y → f x ≤ f y.

Lemma monotone_proper {P : Preorder} {Q : Poset} {f : P → Q}
    (H : is_monotone P Q f)
  : Proper ([≈S] ==> [≈S]) f.
Proof.
  intros x y E. apply leq_antisym; apply H; apply leq_of_equiv.
  - exact E.
  - symmetry. exact E.
Qed.

Definition monotone_resp {P : Preorder} {Q : Poset} {f : P → Q}
    (H : is_monotone P Q f)
  : P →r Q
  := MakeFunS_resp
    {|resp_func := f
    ; resp_proper := monotone_proper H
    |}.
