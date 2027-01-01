From Cats.DomainTheory.Recursive Require Export
  Embedding.

#[local]
Open Scope order_scope.

(** * Towers of Embeddings and Projections

    Transport a stage value to every other stage. Above its
    origin follow embeddings, below it follow projections.
    Recursion on the origin strips one level of the tower,
    avoiding casts along equalities of natural numbers. *)

(** * 嵌入投影塔

    将每层的值送到所有层。向上使用嵌入，向下使用投影。
    对起始层递归时每次去掉塔的第一层，避免沿自然数等式转型。 *)

Definition Steps (X : nat → DCPO)
  := ∀ n, EPPair (X n) (X (S n)).

Definition tail {A : Type} (X : nat → A)
  := λ n, X (S n).

Definition next_steps {X : nat → DCPO} (s : Steps X)
  : Steps (tail X)
  := λ n, s (S n).

Fixpoint rise {X : nat → DCPO} (s : Steps X) (n : nat)
  : ScottMap (X O) (X n)
  := match n with
     | O => ScottId _
     | S k => ScottComp (embed (s k)) (rise s k)
     end.

Fixpoint across {X : nat → DCPO} (s : Steps X) (n : nat)
  : ∀ m, ScottMap (X n) (X m)
  := match n with
     | O => rise s
     | S k => λ m,
         match m with
         | O => ScottComp (proj (s O)) (across (next_steps s) k O)
         | S l => across (next_steps s) k l
         end
     end.

Lemma across_self {X : nat → DCPO} (s : Steps X) (n : nat)
    (x : X n)
  : across s n n x ≈S x.
Proof.
  revert X s x. induction n; intros X s x.
  - reflexivity.
  - exact (IHn _ (next_steps s) x).
Qed.

Lemma across_proj {X : nat → DCPO} (s : Steps X) (n m : nat)
    (x : X n)
  : proj (s m) (across s n (S m) x) ≈S across s n m x.
Proof.
  revert X s m x. induction n; intros X s m x.
  - exact (ep_section (s m) (rise s m x)).
  - destruct m; [reflexivity | exact (IHn _ (next_steps s) m x)].
Qed.

Lemma across_embed {X : nat → DCPO} (s : Steps X) (n m : nat)
    (x : X n)
  : across s (S n) m (embed (s n) x) ≈S across s n m x.
Proof.
  revert X s m x. induction n; intros X s m x.
  - destruct m.
    + exact (ep_section (s O) x).
    + induction m; [reflexivity|].
      exact (scott_proper (embed (s (S m))) _ _ IHm).
  - destruct m.
    + exact (scott_proper (proj (s O)) _ _
        (IHn _ (next_steps s) O x)).
    + exact (IHn _ (next_steps s) m x).
Qed.

(** A thread is a compatible family. Projecting to a stage
    and embedding back gives a lower approximation. *)

(** 线索是沿投影相容的族。投影到某一层再嵌回给出下逼近。 *)

Minks.Mixin IsThread (X : nat → DCPO) (s : Steps X)
    (a : ∀ n, X n)
  :=
  { thread_step (n : nat) : proj (s n) (a (S n)) ≈S a n
  }.

Minks.Struct Thread (X : nat → DCPO) (s : Steps X)
  over  coordinate : (∀ n, X n)
  with  isThread : IsThread [X, s, coordinate].

Arguments thread_step {_ _ _ _} _.

Lemma across_bound {X : nat → DCPO} (s : Steps X)
    (a : ∀ n, X n) (h : IsThread X s a) (n m : nat)
  : across s n m (a n) ≤ a m.
Proof.
  revert X s a h m. induction n; intros X s a h m.
  - induction m; [reflexivity|].
    apply (snd (ep_adj (s m) (rise s m (a O)) (a (S m)))).
    rewrite (@thread_step _ _ _ h m). exact IHm.
  - assert (k : IsThread (tail X) (next_steps s) (λ i, a (S i))).
    { constructor. intro i. exact (@thread_step _ _ _ h (S i)). }
    destruct m.
    + rewrite <- (@thread_step _ _ _ h O).
      exact (scott_mono (f := proj (s O)) _ _ (IHn _ _ _ k O)).
    + exact (IHn _ _ _ k m).
Qed.

(** ** The Domain of Threads

    Compatibility is preserved by pointwise directed joins
    because each projection is continuous. *)

(** ** 相容族的域

    各层投影连续，故逐点有向上确界保持相容性。 *)

Section Threads.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} (s : Steps X).

Definition ThreadPoset
  : Poset@{u u u}.
Proof.
  refine (@PosetOfRelation (Thread X s)
    (λ a b, ∀ n, a n ≤ b n) _).
  split.
  - intros a n. reflexivity.
  - intros a b c h k n. exact (transitivity (h n) (k n)).
Defined.

(** Compute joins of threads one coordinate at a time. *)

(** 逐坐标计算相容族的上确界。 *)

Section CoordinateJoins.
Context {I : Type@{i}} (a : I → ThreadPoset)
    (h : is_directed a).

Definition stage_directed (n : nat)
  : is_directed (λ j, a j n).
Proof.
  split; [exact (fst h)|]. intros j k.
  destruct (snd h j k) as [l [p q]]. exists l. exact (p n, q n).
Defined.

Definition ThreadJoin
  : ThreadPoset.
Proof.
  refine (MakeThread X s (λ n, djoin _ (stage_directed n)) _).
  constructor. intro n.
  pose proof (scott_join (f := proj (s n)) _
    (stage_directed (S n))) as p.
  apply leq_antisym.
  - apply (snd p). intro j.
    exact (leq_trans _ _ _ (leq_of_equiv _ _
      (@thread_step _ _ _ (Thread_isThread _ _ (a j)) n))
      (leq_djoin _ (stage_directed n) j)).
  - apply djoin_leq. intro j.
    exact (leq_trans _ _ _ (leq_of_equiv _ _ (symmetry
      (@thread_step _ _ _ (Thread_isThread _ _ (a j)) n)))
      (fst p j)).
Defined.

End CoordinateJoins.

Definition ThreadPoset_HasDJoin
  : HasDJoin@{u u u i} ThreadPoset.
Proof.
  refine {|djoin := @ThreadJoin; djoin_universal := _|}.
  intros I a h. split.
  - intros j n. exact (leq_djoin _ (stage_directed a h n) j).
  - intros b k n. exact (djoin_leq _ (stage_directed a h n)
      (b n) (λ j, k j n)).
Defined.

Definition ThreadDomain
  : DCPO@{u u u i}
  := DCPOOfPoset ThreadPoset ThreadPoset_HasDJoin.

Definition ReadStage (n : nat)
  : ScottMap ThreadDomain (X n).
Proof.
  refine (@MakeScottMap _ _ (λ a, a n) _).
  constructor.
  - intros a b p. exact (p n).
  - intros I a h. exact (djoin_universal _ (stage_directed a h n)).
Defined.

Definition WriteStage (n : nat)
  : ScottMap (X n) ThreadDomain.
Proof.
  refine (@MakeScottMap _ _
    (λ x, MakeThread X s (λ m, across s n m x)
      {|thread_step m := across_proj s n m x|}) _).
  constructor.
  - intros x y p m. exact (scott_mono (f := across s n m) _ _ p).
  - intros I a h. split.
    + intros j m. exact (fst (scott_join (f := across s n m) a h) j).
    + intros b k m. exact (snd (scott_join (f := across s n m) a h)
        (b m) (λ j, k j m)).
Defined.

Definition Stage (n : nat)
  : EPPair (X n) ThreadDomain.
Proof.
  refine (MakeEPPair (WriteStage n) _).
  refine {|project := ReadStage n
          ; project_embed := _
          ; embed_project := _|}.
  - exact (across_self s n).
  - intros a m. exact (across_bound s _ (Thread_isThread _ _ a) n m).
Defined.

End Threads.
