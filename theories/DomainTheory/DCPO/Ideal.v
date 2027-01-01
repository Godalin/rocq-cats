From Cats.DomainTheory.DCPO Require Export
  Core.
From Cats.Order Require Export
  Filter.

#[local]
Open Scope order_scope.

(** * Ideal Completion

    The union of an inhabited directed family of ideals is
    again an ideal. At a common stage the two given members
    admit a common upper bound. No choice of representatives
    or of a global upper bound is needed. *)

(** * 理想完备化

    非空有向理想族的并仍为理想。把两个元素送入族中同一项，
    即可在该项中取得公共上界。无须选取代表元或全局上界。 *)

Section IdealUnions.
Universes u e r m.
Context (P : Preorder@{u e r}).

Definition IdealPoset
  : Poset
  := PredicateFamilyPoset (λ A : OrderIdeal@{u e r m} P,
    UpperSet_upperMember P^od A).

Definition ideal_union {I : Type@{m}} (a : I → IdealPoset)
    (h : is_directed a)
  : IdealPoset.
Proof.
  pose (U := ajoin (S := LowerSetFrame P) (λ i, a i)).
  refine (OrderFilterOfUpperSet P^od U _).
  constructor.
  - destruct (ideal_inhabited (P := P) (a (fst h))) as [x hx].
    exists x. exists (fst h). exact hx.
  - intros x y [i v] [j w].
    destruct (snd h i j) as [k [p q]].
    destruct (ideal_bound (P := P) (a k) x y (p x v) (q y w))
      as [z [t b]].
    exists z. exact ((k; t), b).
Defined.

Definition IdealPoset_HasDJoin
  : HasDJoin@{_ _ _ m} IdealPoset.
Proof.
  refine {|djoin := @ideal_union; djoin_universal := _|}.
  intros I a h. split.
  - intros i x v. exists i. exact v.
  - intros z b x [i v]. exact (b i x v).
Defined.

Definition IdealCompletion
  : DCPO
  := DCPOOfPoset IdealPoset IdealPoset_HasDJoin.

End IdealUnions.

(** ** Principal Ideals as Compact Elements

    Each ideal is a directed join of the principal ideals of
    its members. The index type stores points together with
    membership. Both points and comparisons must fit this size. *)

(** ** 主理想作为紧元素

    每个理想是其元素所生成的主理想的有向上确界。
    指标保存点及其隶属见证，点和比较均须放入相应宇宙。 *)

Section PrincipalBasis.
Universes u e r m.
Constraint u <= m, r <= m.
Context {P : Preorder@{u e r}}.
Let D : DCPO@{_ _ _ m} := IdealCompletion P.

Definition principal (x : P) : D := PrincipalIdeal x.

Definition principal_leq (x : P) (A : D)
  : principal x ≤ A ↔ A x
  := PrincipalLower_leq x A.

Definition principal_order (x y : P)
  : principal x ≤ principal y ↔ x ≤ y
  := principal_leq x (principal y).

(** A least element generates the least inhabited ideal. *)

(** 最小元生成最小的非空理想。 *)

Definition IdealCompletion_HasBottom `{!HasBottom P}
  : HasBottom D.
Proof.
  refine (BottomOfLeast (principal ⊥) _).
  intro A. apply (snd (principal_leq _ A)).
  destruct (ideal_inhabited (P := P) A) as [x h].
  exact (lower_closed (P := P) A x ⊥ (bottom_leq x) h).
Defined.

Definition principal_compact (x : P)
  : is_compact (principal x).
Proof.
  intros I a h p.
  exact (fst (PrincipalLower_leq_ajoin (P := P) x
    (λ i, a i)) p).
Defined.

Definition principal_basis (A : D) (i : ∃ x : P, A x)
  : D
  := principal i.1.

Definition ideal_family_directed {Q : Preorder} {f : P → Q}
    (h : is_monotone P Q f) (A : D)
  : is_directed (λ i : (∃ x : P, A x), f i.1).
Proof.
  split; [exact (ideal_inhabited (P := P) A) |].
  intros [x p] [y q].
  destruct (ideal_bound (P := P) A x y p q) as [z [v [a b]]].
  exists (z; v). exact (h x z a, h y z b).
Defined.

Definition principal_directed (A : D)
  : is_directed (principal_basis A)
  := ideal_family_directed (Q := D) (f := principal)
    (λ x y, snd (principal_order x y)) A.

Definition principal_join (A : D)
  : is_ajoin (principal_basis A) A.
Proof.
  split.
  - intros [x p]. exact (snd (principal_leq x A) p).
  - intros B h x p. exact (fst (principal_leq x B) (h (x; p))).
Defined.

Definition IdealCompletion_IsAlgebraic
  : IsAlgebraic D.
Proof.
  constructor. intro A. exists (∃ x : P, A x), (principal_basis A).
  exact (principal_directed A,
    ((λ i, principal_compact i.1), principal_join A)).
Defined.

Definition IdealDomain
  : AlgebraicDCPO
  := AlgebraicDCPOOfDCPO D IdealCompletion_IsAlgebraic.

(** Approximation factors through a principal ideal. *)

(** 逼近关系恰好经某个主理想分解。 *)

Definition ideal_way_below (A B : D)
  : A ≪ B ↔ ∃ x, A ≤ principal x ∧ B x.
Proof.
  split.
  - intro h.
    destruct (h _ _ (principal_directed B)
      (snd (principal_join B) _
        (leq_djoin _ (principal_directed B))))
      as [[x v] p].
    exists x. exact (p, v).
  - intros [x [p q]]. exact (way_below_mono p (principal_compact x)
      (snd (principal_leq x B) q)).
Defined.

(** The compact ideals are exactly the principal ideals. *)

(** 紧理想恰好是主理想。 *)

Definition compact_iff_principal (A : D)
  : is_compact A ↔ ∃ x, A ≈S principal x.
Proof.
  split.
  - intro k. destruct (fst (ideal_way_below A A) k) as [x [p v]].
    exists x. exact (leq_antisym _ _ p (snd (principal_leq x A) v)).
  - intros [x e]. destruct (fst (poset_equiv _ _) e) as [a b].
    exact (way_below_mono a (principal_compact x) b).
Defined.

(** ** Free Directed Completion

    A monotone map extends by taking the join of its values
    on an ideal. The principal presentation forces uniqueness. *)

(** ** 自由有向完备化

    对理想中的所有函数值取上确界即可延拓单调映射。
    主理想表示保证延拓的唯一性。 *)

Section Extension.
Context {E : DCPO@{_ _ _ m}} (f : P → E) (h : is_monotone P E f).

Let values (A : D) (i : ∃ x : P, A x) := f i.1.

Let directed_values (A : D)
  : is_directed (values A)
  := ideal_family_directed h A.

Definition ideal_ext (A : D)
  : E
  := djoin (values A) (directed_values A).

Definition ideal_ext_bound {A : D} {x : P} (v : A x)
  : f x ≤ ideal_ext A
  := leq_djoin _ (directed_values A) (x; v).

Definition ideal_ext_mono
  : is_monotone D E ideal_ext.
Proof.
  intros A B p. apply djoin_leq.
  intros [x v]. exact (ideal_ext_bound (A := B) (p x v)).
Defined.

Definition IdealExt
  : ScottMap D E.
Proof.
  refine (MakeScottMap ideal_ext _). constructor.
  - exact ideal_ext_mono.
  - intros I a d. split.
    + intro i. exact (ideal_ext_mono _ _ (leq_djoin a d i)).
    + intros z b. change (ideal_ext (djoin a d) ≤ z).
      apply djoin_leq. intros [x [i v]].
      exact (leq_trans _ _ _ (ideal_ext_bound (A := a i) v) (b i)).
Defined.

Lemma IdealExt_β (x : P)
  : IdealExt (principal x) ≈S f x.
Proof.
  apply leq_antisym.
  - apply djoin_leq. intros [y p]. exact (h y x p).
  - exact (ideal_ext_bound (A := principal x) (x := x)
      (reflexivity x)).
Qed.

Lemma IdealExt_unique (g : ScottMap D E)
    (k : ∀ x, g (principal x) ≈S f x) (A : D)
  : g A ≈S IdealExt A.
Proof.
  pose proof (scott_preserves g _ (principal_directed A) A
    (principal_join A)) as b.
  apply leq_antisym.
  - apply (snd b). intros [x v].
    change (g (principal x) ≤ ideal_ext A).
    rewrite (k x). exact (ideal_ext_bound (A := A) v).
  - apply djoin_leq. intros [x v]. change (f x ≤ g A).
    rewrite <- (k x). exact (fst b (x; v)).
Qed.

End Extension.
End PrincipalBasis.
