From Cats.DomainTheory.DCPO Require Export
  Core.

#[local]
Open Scope order_scope.

(** * Function Domains

    The common ambient level accommodates points, comparisons
    and small families. A Scott map stores a law quantifying
    over index types, so their level is strictly smaller. *)

(** * 函数域

    共同的环境宇宙容纳点、比较见证和小族。Scott 映射保存
    对指标类型量化的定律，故指标宇宙严格小于环境宇宙。 *)

Section Functions.
Universes u i.
Constraint i < u.
Context (D E : DCPO@{u u u i}).

Definition ScottPoset
  : Poset@{u u u}
  := MapPoset (E := E) (ScottMap_scottFunction D E).

(** Take the join separately at each argument. To show that
    the result preserves joins, bound each row by a common
    upper bound for the columns. *)

(** 在每个自变量处逐点取上确界。为证明所得映射保持上确界，
    用各列的公共上界逐行估计。 *)

Section Pointwise.
Context {I : Type@{i}} (f : I → ScottPoset) (h : is_directed f).

Definition eval_directed (x : D)
  : is_directed (λ j, f j x).
Proof.
  split; [exact (fst h)|]. intros j k.
  destruct (snd h j k) as [l [a b]]. exists l. exact (a x, b x).
Defined.

Definition point_join (x : D)
  : E
  := djoin _ (eval_directed x).

Definition point_join_mono
  : is_monotone D E point_join.
Proof.
  intros x y p. apply djoin_leq. intro j.
  transitivity (f j y).
  - exact (scott_mono (f := f j) _ _ p).
  - exact (leq_djoin _ (eval_directed y) j).
Defined.

Definition ScottJoin
  : ScottPoset.
Proof.
  refine (@MakeScottMap D E point_join _).
  constructor; [exact point_join_mono|].
  intros J a d.
  exact (ajoin_columns (P := E) (λ i j, f i (a j))
    (λ i, f i (djoin a d)) _
    (λ i, scott_join (f := f i) a d)
    (djoin_universal _ (eval_directed _))
    _ (λ j, djoin_universal _ (eval_directed (a j)))).
Defined.

End Pointwise.

Definition ScottPoset_HasDJoin
  : HasDJoin@{u u u i} ScottPoset.
Proof.
  refine {|djoin := @ScottJoin; djoin_universal := _|}.
  intros I f h. split.
  - intros j x. exact (leq_djoin _ (eval_directed f h x) j).
  - intros g k x. exact (djoin_leq _ (eval_directed f h x)
      (g x) (λ j, k j x)).
Defined.

Definition ScottExp
  : DCPO@{u u u i}
  := DCPOOfPoset ScottPoset ScottPoset_HasDJoin.

End Functions.

(** ** Joint Continuity of Evaluation

    Given two indices, directedness supplies one above both.
    Hence the diagonal already has the same join as the full
    two-index family of evaluations. *)

(** ** 求值的联合连续性

    有向性为任意两个指标给出共同的上界指标。
    因而对角族与整个双指标求值族具有相同的上确界。 *)

Section Evaluation.
Universes u i.
Constraint i < u.
Context {D E : DCPO@{u u u i}}.

Lemma ScottExp_at (f g : ScottExp D E) (e : f ≈S g) (x : D)
  : f x ≈S g x.
Proof. exact (leq_antisym _ _ (fst e x) (snd e x)). Qed.

Lemma ScottExp_ext (f g : ScottExp D E) (e : ∀ x, f x ≈S g x)
  : f ≈S g.
Proof.
  split; intro x; apply leq_of_equiv; [apply e|symmetry; apply e].
Qed.

Lemma eval_join {I : Type@{i}} (f : I → ScottExp D E)
    (a : I → D) (h : is_directed f) (k : is_directed a)
    (both : ∀ j l, ∃ t, f j ≤ f t ∧ a l ≤ a t)
  : is_ajoin (λ j, f j (a j)) (djoin f h (djoin a k)).
Proof.
  refine (ajoin_cofinal (P := E) (λ i j, f i (a j))
    (λ i, f i (djoin a k)) _
    (λ i, scott_join (f := f i) a k)
    (djoin_universal _ (eval_directed D E f h _))
    (λ i, i) (λ j, j) _).
  intros j l. destruct (both j l) as [t [p q]]. exists t.
  exact (leq_trans _ _ _ (p (a l)) (scott_mono (f := f t) _ _ q)).
Qed.

End Evaluation.
