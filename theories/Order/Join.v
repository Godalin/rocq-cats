From Cats.Order Require Export
  Complete.

#[local]
Open Scope order_scope.

(** * Pointwise Joins and Evaluation

    Each row has a join. Taking the join down each column
    commutes with taking the join along a row. If the diagonal
    dominates every entry, it has the same join as the matrix.
    Neither argument requires the whole order to be complete. *)

(** * 逐点上确界与求值

    每一行都有上确界时，逐列取上确界与逐行取上确界可以交换。
    若每个元素都在某一对角项之下，则对角族与整个矩阵具有相同的
    上确界。这两个结论均不要求整个序完备。 *)

Section Matrix.
Context {P : Preorder} {I J : Type}
  (v : I → J → P) (row : I → P) (z : P)
  (rows : ∀ i, is_ajoin (v i) (row i))
  (total : is_ajoin row z).

Lemma ajoin_columns (col : J → P)
    (cols : ∀ j, is_ajoin (λ i, v i j) (col j))
  : is_ajoin col z.
Proof.
  split.
  - intro j. apply (snd (cols j)). intro i.
    change (v i j ≤ z). transitivity (row i).
    + exact (fst (rows i) j).
    + exact (fst total i).
  - intros y b. apply (snd total). intro i.
    apply (snd (rows i)). intro j.
    change (v i j ≤ y). transitivity (col j).
    + exact (fst (cols j) i).
    + exact (b j).
Qed.

Lemma ajoin_cofinal {K : Type} (a : K → I) (b : K → J)
    (cover : ∀ i j, ∃ k, v i j ≤ v (a k) (b k))
  : is_ajoin (λ k, v (a k) (b k)) z.
Proof.
  split.
  - intro k. change (v (a k) (b k) ≤ z). transitivity (row (a k)).
    + exact (fst (rows (a k)) (b k)).
    + exact (fst total (a k)).
  - intros y h. apply (snd total). intro i.
    apply (snd (rows i)). intro j.
    destruct (cover i j) as [k p].
    exact (leq_trans _ _ _ p (h k)).
Qed.

End Matrix.

(** Transport a preservation proof to any presentation of
    the source join, for either chains or directed families. *)

(** 将保持上确界的证明移到源上确界的任意表示上。
    这对递增链和有向族都适用。 *)

Lemma map_ajoin {P Q : Preorder} {f : P → Q}
    (m : is_monotone P Q f) {I : Type} (a : I → P)
    {x y : P} (k : is_ajoin a x)
    (p : is_ajoin (λ j, f (a j)) (f x)) (h : is_ajoin a y)
  : is_ajoin (λ j, f (a j)) (f y).
Proof.
  split.
  - intro j. exact (m _ _ (fst h j)).
  - intros z b. exact (leq_trans _ _ _
      (m _ _ (snd h x (fst k))) (snd p z b)).
Qed.

(** The pointwise order on a family of maps does not depend
    on the class of joins they preserve. *)

(** 映射族的逐点序不依赖映射所保持的上确界种类。 *)

Definition MapPoset {A : Type} {E : Preorder} {M : Type}
    (run : M → A → E)
  : Poset.
Proof.
  refine (@PosetOfRelation M (λ f g, ∀ x, run f x ≤ run g x) _).
  split.
  - intros f x. reflexivity.
  - intros f g h a b x. exact (transitivity (a x) (b x)).
Defined.

(** Products carry the coordinatewise order. *)

(** 积配备逐坐标的序。 *)

Definition PairPoset (D E : Preorder)
  : Poset.
Proof.
  refine (@PosetOfRelation (D * E)%type
    (λ x y, fst x ≤ fst y ∧ snd x ≤ snd y) _).
  split.
  - intro x. split; reflexivity.
  - intros x y z p q. exact (transitivity (fst p) (fst q),
      transitivity (snd p) (snd q)).
Defined.

Lemma pair_ajoin {D E : Preorder} {I : Type}
    (a : I → PairPoset D E) {x : D} {y : E}
    (p : is_ajoin (λ i, fst (a i)) x)
    (q : is_ajoin (λ i, snd (a i)) y)
  : is_ajoin a (x, y).
Proof.
  split.
  - intro i. exact (fst p i, fst q i).
  - intros z h. exact (snd p _ (λ i, fst (h i)),
      snd q _ (λ i, snd (h i))).
Qed.
