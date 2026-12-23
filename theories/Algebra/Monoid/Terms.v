From Cats Require Export
  Instance.Set.Word.
From Cats.Set Require Import
  Relation.Congruence.

#[local]
Open Scope algebra_scope.

(** * The Equations of a Monoid

    A term over [X] remembers its parentheses and its occurrences
    of the unit. Generate equality from the specified equality of
    variables, associativity and the two unit laws. *)

(** * 幺半群的等式

    [X] 上的项保留括号和单位元的每次出现。由变量的指定相等、
    结合律和两条单位律生成项之间的相等。 *)

Section Terms.
Context (X : SetC).

Inductive MonoidTerm : Type :=
  | term_var (x : X)
  | term_unit
  | term_mul (s t : MonoidTerm).

Inductive MonoidEquation : crelation MonoidTerm :=
  | equation_var (x y : X) : x ≈S y →
      MonoidEquation (term_var x) (term_var y)
  | equation_unit_l s : MonoidEquation (term_mul term_unit s) s
  | equation_unit_r s : MonoidEquation (term_mul s term_unit) s
  | equation_assoc s t r
    : MonoidEquation (term_mul (term_mul s t) r)
        (term_mul s (term_mul t r)).

(** Fix either factor of a product. The general equational closure
    supplies nested replacement and the equivalence rules. *)

(** 固定乘积中的任一因子。一般等式闭包提供嵌套项中的替换规则
    以及等价关系的各条规则。 *)

Definition MonoidContexts
  : ContextSystem (λ _ : unit, MonoidTerm)
  :=
  {|context_operation _ _ := (MonoidTerm + MonoidTerm)%type
  ; context_action _ _ c x :=
    match c with
    | inl t => term_mul x t
    | inr s => term_mul s x
    end
  |}.

Definition MonoidTermEq
  := EquationalClos MonoidContexts (λ _, MonoidEquation) tt.

Definition MonoidTermS
  : SetC
  := MakeSetC MonoidTerm
    {|set_equiv := MonoidTermEq
    ; set_equivalence := EquationalClos_Equivalence _ _ _
    |}.

(** Multiplication respects derivations by replacing one factor at
    a time. Each monoid law is a single generating equation. *)

(** 逐个替换因子可知乘法保持等式推导。
    每条幺半群定律本身就是一条生成等式。 *)

#[program]
Definition TermMonoid
  : Monoid
  := MakeMonoid MonoidTermS
    {|bop := term_mul
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := term_unit
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}.
Next Obligation.
  intros s t E x y F.
  refine (equation_trans (y := term_mul t x) _ _).
  - exact (equation_context (i := tt) (j := tt)
      (K := MonoidContexts) (inl x) E).
  - exact (equation_context (i := tt) (j := tt)
      (K := MonoidContexts) (inr t) F).
Qed.
Next Obligation. apply equation_step. apply equation_assoc. Qed.
Next Obligation. apply equation_step. apply equation_unit_l. Qed.
Next Obligation. apply equation_step. apply equation_unit_r. Qed.

#[program]
Definition variable_resp
  : X →r TermMonoid
  := MakeFunS_resp {|resp_func := term_var|}.
Next Obligation.
  intros x y H. apply equation_step. exact (equation_var x y H).
Qed.

(** ** Interpretation

    An assignment into any monoid extends to a homomorphism.
    The fold for equational derivations reduces soundness to
    compatibility with both contexts and the generating laws. *)

(** ** 解释

    到任意幺半群的赋值可延拓成同态。等式推导的折叠原理
    将可靠性归结为两种上下文的相容性和各条生成定律。 *)

Context (M : Monoid) (f : X →r M).

Fixpoint eval_term (t : MonoidTerm)
  : M
  := match t with
     | term_var x => f x
     | term_unit => 1
     | term_mul s t => eval_term s ⋅ eval_term t
     end.

#[program]
Definition EvalTermMap
  : MonoidMap TermMonoid M
  := MakeMonoidMap (MakeFunS_resp {|resp_func := eval_term|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation.
  refine (equational_closure_preserves MonoidContexts
    (S := λ _ s t, eval_term s ≈S eval_term t) _ _ _ tt).
  - intros i j [t|s] x y H; cbn; apply bop_proper;
      first [exact H | reflexivity].
  - intro i. split.
    + intro x. reflexivity.
    + intros x y E. symmetry. exact E.
    + intros x y z E F. transitivity (eval_term y); assumption.
  - intros i x y E. destruct E; cbn.
    + apply func_proper. assumption.
    + apply unit_l.
    + apply unit_r.
    + apply assoc.
Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

End Terms.

Arguments term_var {_} _.
Arguments term_unit {_}.
Arguments term_mul {_} _ _.

(** * Words as Normal Forms

    Use the common universe bound of the free monoid construction.
    Reading a term as a word forgets all units and parentheses.
    Folding the word back inserts the variables in their original
    order. *)

(** * 作为正规形的词

    沿用自由幺半群构造的共同宇宙上界。将项读作词会忘掉单位元
    和括号。将词折叠回项时，变量依原来的次序出现。 *)

Section NormalForms.
Universe u.
Context (X : SetC@{u u}).

Definition term_word
  : Hom[MonoidCat] (TermMonoid X) (FreeMonoid X)
  := EvalTermMap X (FreeMonoid X) (letter_resp X).

Definition word_term
  : Hom[MonoidCat] (FreeMonoid X) (TermMonoid X)
  := extend_letters X (TermMonoid X) (variable_resp X).

Lemma word_term_word (t : TermMonoid X)
  : word_term (term_word t) ≈S t.
Proof.
  induction t as [x| |s IH t JH].
  - exact (extend_letters_β X (TermMonoid X) (variable_resp X) x).
  - exact (map_unit (f := word_term)).
  - change (term_mul s t) with ((s : TermMonoid X) ⋅ t).
    rewrite (map_bop (f := term_word)), (map_bop (f := word_term)).
    exact (bop_proper _ _ IH _ _ JH).
Qed.

(** The composite and the identity agree on every letter, so
    uniqueness of the free extension identifies them. *)

(** 复合与恒等在每个字母上相等，由自由延拓的唯一性即得结论。 *)

Lemma term_word_term (w : FreeMonoid X)
  : term_word (word_term w) ≈S w.
Proof.
  transitivity (extend_letters X (FreeMonoid X) (letter_resp X) w).
  - refine (extend_letters_unique X _ _
      (term_word ∘ word_term) _ w).
    intro x. exact (func_proper term_word _ _
      (extend_letters_β X (TermMonoid X) (variable_resp X) x)).
  - symmetry.
    refine (extend_letters_unique X _ _
      (@Cat.Core.id MonoidCat (FreeMonoid X)) _ w).
    intro x. reflexivity.
Qed.

Definition TermMonoidIso
  : TermMonoid X ≅[MonoidCat] FreeMonoid X
  := (term_word; (word_term; (word_term_word, term_word_term))).

(** Words agree exactly when the laws equate their terms. *)

(** 两个词相等，当且仅当对应的项可由定律推出相等。 *)

Theorem term_word_complete (s t : MonoidTerm X)
  : MonoidTermEq X s t ↔ term_word s ≈S term_word t.
Proof.
  split.
  - apply (func_proper term_word).
  - intro H. change (carrier_equiv (TermMonoid X) s t).
    rewrite <- (word_term_word s), <- (word_term_word t).
    exact (func_proper word_term _ _ H).
Qed.
End NormalForms.
