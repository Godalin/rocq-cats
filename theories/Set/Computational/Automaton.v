From Cats Require Export Algebra.Monoid.Action.
From Cats.Set.Category Require Export Word.
From Cats Require Import
  Cat.Functor.Core
  Cat.Natural
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.
From Cats.Set Require Import
  Constant
  Pointed.

Local Open Scope algebra_scope.

(** * From Letters to Actions

    A map between actions of a free monoid is equivariant exactly
    when it commutes with each generator. The target category is
    arbitrary, so this argument also covers right actions. *)

(** * 从字母到作用

    自由幺半群的作用之间的映射等变，当且仅当它与每个生成元交换。
    目标范畴任意，因此同一论证也适用于右作用。 *)

Definition equivariant_letters {A : SetC} {C : Cat}
    {F G : Fct B(FreeMonoid A) C} (f : Hom (F tt) (G tt))
  := @equivariant_generators A (FreeMonoid A) C F G
       (letter_resp A) f (word_induction A).

(** ** Deterministic Automata with Output

    Choose a state setoid, a starting state, a respectful transition
    for each letter and an observation of each state. Boolean outputs
    give language recognition. *)

(** ** 带输出的确定性自动机

    选取状态广集、初态、每个字母对应的保相等转移和状态的观测。
    输出为布尔值时得到语言识别。 *)

Minks.Mixin HasAutomaton (A O Q : SetC)
  :=
  { transition : A →r (Q →S Q)
  ; observe : Q →r O
  }.

Minks.Struct Automaton (A O : SetC)
  extends PointedSetC
  with  hasAutomaton : HasAutomaton [A, O, baseSet].

Arguments Automaton_hasAutomaton {_ _} _.
Arguments transition {_ _ _} _.
Arguments observe {_ _ _} _.

(** ** Reading Left to Right

    Multiplication in an endomorphism monoid is composition. Use the
    opposite category for the transition representation so that the
    left word runs first. *)

(** ** 从左往右读取

    自态射幺半群的乘法是复合。用反范畴中的自态射表示转移，
    使左边的词先运行。 *)

Section Execution.
Universe u.
Let C := SetCat@{u u _ _}.
Context {A : C} {O : SetC} (D : Automaton A O).

Let E := EndMonoid (C^op) D.

Definition transition_map
  : MonoidMap (FreeMonoid A) E
  := extend_letters A E (transition (Automaton_hasAutomaton D)).

Definition TransitionF : Fct B(FreeMonoid A) (C^op)
  := ActionOfMapF transition_map.

Definition RunF : Fct (B(FreeMonoid A)^op) C
  := FromDoubleOpF ∘F TransitionF^opF.

(** Run a word from any state. The start state enters only in the output. *)

(** 从任意状态运行一个词。只有计算输出时才用到初态。 *)

Definition run (w : FreeMonoid A) : D →r D
  := fmap RunF (X := tt) (Y := tt) w.

Global Instance run_proper
  : Proper ([≈S] ==> [≈S]) run.
Proof. exact (func_proper transition_map). Qed.

Lemma run_empty (q : D) : run 1 q ≈S q.
Proof. exact (@map_unit (FreeMonoid A) E transition_map _ q). Qed.

Lemma run_append (v w : FreeMonoid A) (q : D)
  : run (v ⋅ w) q ≈S run w (run v q).
Proof. exact (map_bop (f := transition_map) v w q). Qed.

Lemma run_letter (a : A) (q : D)
  : run (letter_resp A a) q ≈S transition
    (Automaton_hasAutomaton D) a q.
Proof.
  exact (extend_letters_β A E (transition
    (Automaton_hasAutomaton D)) a q).
Qed.

Program Definition behavior_resp : FreeMonoid A →r O
  := MakeFunS_resp
    {|resp_func w := observe
      (Automaton_hasAutomaton D) (run w (point : D))|}.
Next Obligation.
  intros v w H. apply func_proper.
  exact (run_proper v w H (point : D)).
Qed.

(** Observing after a final letter only needs one more transition. *)

(** 读取末尾字母后作观测，只需要再执行一次转移。 *)

Lemma behavior_append_letter (w : FreeMonoid A) (a : A)
  : behavior_resp (w ⋅ letter_resp A a)
    ≈S observe (Automaton_hasAutomaton D)
         (transition (Automaton_hasAutomaton D) a (run w (point : D))).
Proof.
  apply (@func_proper _ _ (observe (Automaton_hasAutomaton D))).
  rewrite run_append, run_letter. reflexivity.
Qed.

End Execution.

(** ** Comparing Automata

    A state map commuting with each letter gives a natural
    transformation of the two right actions. Start and output
    compatibility are only needed to compare observations. *)

(** ** 比较自动机

    与每个字母交换的状态映射给出两个右作用之间的自然变换。
    只有比较观测结果时才需要初态与输出相容。 *)

Section Simulation.
Universe u.
Context {A : SetC@{u u}} {O : SetC} {D E : Automaton A O} (f : D →r E)
    (step : ∀ (a : A) (q : D),
      f (transition (Automaton_hasAutomaton D) a q)
      ≈S transition (Automaton_hasAutomaton E) a (f q)).

Definition SimulationN : RunF D ⇒ RunF E.
Proof.
  assert (H : is_equivariant (F := TransitionF E) (G := TransitionF D) f).
  { apply (snd (equivariant_letters (F := TransitionF E)
      (G := TransitionF D) f)).
    intros a q. change (run E (letter_resp A a) (f q)
      ≈S f (run D (letter_resp A a) q)).
    rewrite !run_letter. symmetry. apply step. }
  exact (FromDoubleOpF ∘Nl (EquivariantN H)^opN).
Defined.

Lemma simulation_run (w : FreeMonoid A) (q : D)
  : f (run D w q) ≈S run E w (f q).
Proof.
  exact (nat_naturality SimulationN (X := tt) (Y := tt) w q).
Qed.

Lemma simulation_behavior (start : f (point : D) ≈S (point : E))
    (out : ∀ q, observe (Automaton_hasAutomaton D) q
      ≈S observe (Automaton_hasAutomaton E) (f q))
  : behavior_resp D ≈S behavior_resp E.
Proof.
  intro w. transitivity (observe (Automaton_hasAutomaton E)
    (f (run D w (point : D)))).
  - apply out.
  - apply (@func_proper _ _ (observe (Automaton_hasAutomaton E))).
    rewrite simulation_run.
    apply func_proper. exact start.
Qed.

End Simulation.

(** ** Remembering the Last Letter

    One machine remembers the last letter. A second keeps two
    consecutive letters but reports only the last. Projection forgets
    the older letter and preserves the output on every word. *)

(** ** 记住最后一个字母

    一台机器记住最后一个字母，另一台保存相邻的两个字母但只报告最后一个。
    投影忘掉较早的字母，保持所有词上的输出。 *)

Section LastLetters.
Universe u.
Context {A : SetC@{u u}} (d : A).

Program Definition LastLetter : Automaton A A
  := MakeAutomaton A A A {|point := d|}
    {|transition := MakeFunS_resp {|resp_func a := const[A] a|}
    ; observe := id_resp
    |}.
Next Obligation. intros a b E q. exact E. Qed.

Program Definition LastTwo : Automaton A A
  := MakeAutomaton A A (A × A)%ob {|point := (d,d)|}
    {|transition := MakeFunS_resp
      {|resp_func a := MakeFunS_resp
        {|resp_func q := (snd q,a)|}
      |}
    ; observe := π2[A,A]
    |}.
Next Obligation.
  intros [x y] [x' y'] [_ H]. split; [exact H | reflexivity].
Qed.
Next Obligation. intros a b E q. split; [reflexivity | exact E]. Qed.

Lemma last_two_behavior
  : behavior_resp LastTwo ≈S behavior_resp LastLetter.
Proof.
  apply (simulation_behavior (D := LastTwo) (E := LastLetter) π2[A,A]).
  - intros a q. reflexivity.
  - reflexivity.
  - intro q. reflexivity.
Qed.

Lemma last_letter_append (w : FreeMonoid A) (a : A)
  : behavior_resp LastLetter (w ⋅ letter_resp A a) ≈S a.
Proof. exact (behavior_append_letter LastLetter w a). Qed.

End LastLetters.
