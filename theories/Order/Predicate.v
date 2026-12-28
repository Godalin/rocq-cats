From Cats Require Export
  Order.Galois.

Local Open Scope order_scope.

(** * Families of Types Ordered by Entailment

    Over an index type, a comparison is a family of maps on witnesses.
    Equality means mutual entailment. The indices of joins and meets
    may be as large as the fibers. *)

(** * 按蕴含排序的类型族

    在指标类型上，比较是作用于见证的一族映射。相等指相互蕴含。
    上下确界的指标可以和纤维一样大。 *)

Section Predicates.
Universes x u.
Context (X : Type@{x}).

Definition entails (P Q : X → Type@{u})
  := ∀ x, P x → Q x.

Definition Entails_PreOrder : PreOrder entails
  :=
  {|PreOrder_Reflexive P x p := p
  ; PreOrder_Transitive P Q R f g x p := g x (f x p)
  |}.

Definition PredicatePoset : Poset
  := @PosetOfRelation _ entails Entails_PreOrder.

(** A dependent product supplies a witness at every index. *)

(** 依赖积在每个指标处给出一个见证。 *)

Definition PredicatePoset_HasAMeet
  : HasAMeet@{_ _ _ u} PredicatePoset.
Proof.
  refine {|ameet (I : Type@{u}) (f : I → PredicatePoset) x := ∀ i, f i x
         ; ameet_universal := _|}.
  intros I f. split.
  - exact (λ i x h, h i).
  - exact (λ z h x p i, h i x p).
Defined.

(** A dependent sum keeps the index together with its witness. *)

(** 依赖和保留指标及其见证。 *)

Definition PredicatePoset_HasAJoin
  : HasAJoin@{_ _ _ u} PredicatePoset.
Proof.
  refine (AJoinOfUniversal (S := PredicatePoset)
    (λ I f x, ∃ i, f i x) _).
  intros I f. split.
  - exact (λ i x h, existT (λ j, f j x) i h).
  - exact (λ z h x p, h p.1 x p.2).
Defined.

Definition PredicateLattice : CompleteLattice
  := CompleteLatticeOfHasCompleteLattice PredicatePoset
       (MakeHasCompleteLattice PredicatePoset
         PredicatePoset_HasAMeet PredicatePoset_HasAJoin).

End Predicates.

(** ** Quantification Along a Projection

    Ignoring one coordinate has an existential left adjoint and a
    universal right adjoint. Both transposes act on actual witnesses. *)

(** ** 沿投影量化

    忽略一个坐标的左伴随为存在量化，右伴随为全称量化。
    两个转置都作用于实际见证。 *)

Section Quantification.
Context {X I : Type}.

Definition weaken_predicate (P : PredicatePoset X)
  : PredicatePoset (X * I)
  := λ a, P (fst a).

Definition exists_predicate (P : PredicatePoset (X * I))
  : PredicatePoset X
  := λ x, ∃ i, P (x,i).

Definition forall_predicate (P : PredicatePoset (X * I))
  : PredicatePoset X
  := λ x, ∀ i, P (x,i).

Definition exists_galois : is_galois exists_predicate weaken_predicate.
Proof.
  intros P Q. split.
  - intros h [x i] p. exact (h x (existT (λ j, P (x,j)) i p)).
  - intros h x [i p]. exact (h (x,i) p).
Defined.

Definition forall_galois : is_galois weaken_predicate forall_predicate.
Proof.
  intros P Q. split.
  - exact (λ h x p i, h (x,i) p).
  - intros h [x i] p. exact (h x p i).
Defined.

End Quantification.

(** ** A Monotone Map That Does Not Preserve Joins

    Universal quantification over a Boolean coordinate is a right
    adjoint. Every Boolean is true or false, but neither alternative
    holds for both values. *)

(** ** 不保并的单调映射

    对布尔坐标作全称量化是右伴随。每个布尔值都是真或假，
    但两种情况都不能各自对所有布尔值成立。 *)

Section UniversalQuantification.
Let P := CompleteLatticeToLattice (PredicateLattice (unit * bool)).
Let Q := CompleteLatticeToLattice (PredicateLattice unit).
Let is_true : P := λ p, snd p = true.
Let is_false : P := λ p, snd p = false.
Let all : P → Q := forall_predicate.

Definition forall_bool_monotone
  : is_monotone P Q all
  := galois_monotone_r forall_galois.

Lemma forall_bool_not_join
  : ¬ (all (is_true ⊔ is_false) ≈S all is_true ⊔ all is_false).
Proof.
  intro E.
  assert (H : all (is_true ⊔ is_false) tt).
  { intros [|].
    - exists true. reflexivity.
    - exists false. reflexivity. }
  destruct (fst E tt H) as [[|] h].
  - specialize (h false). discriminate.
  - specialize (h true). discriminate.
Qed.
End UniversalQuantification.

(** Order a family by entailment of the represented predicates.
    Equality ignores any additional evidence in [A]. *)

(** 按所表示谓词之间的蕴含排序。相等忽略 [A] 中的额外见证。 *)

Definition PredicateFamilyPoset {X A : Type} (member : A → X → Type)
  : Poset.
Proof.
  refine (@PosetOfRelation A (λ U V, entails X (member U)
    (member V)) _).
  split.
  - exact (λ _ x u, u).
  - exact (λ _ _ _ f g x u, g x (f x u)).
Defined.
