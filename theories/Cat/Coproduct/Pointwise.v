From Cats Require Export
  Cat.Functor.Core
  Cat.Coproduct.Indexed
  Cat.Natural.

(** * Pointwise Coproducts of Functors *)

(** * 函子的逐点余积 *)

(** The universal property with a specified family of injections. *)

(** 带指定注入族的余积泛性质。 *)

Definition is_sum {C : Cat} {I : Type} {P : I → C} {W : C}
    (i : ∀ n, Hom (P n) W)
  := ∀ (B : C) (f : ∀ n, Hom (P n) B),
    ∃ h : Hom W B, is_unique (λ h, ∀ n, h ∘ i n ≈ f n) h.

Definition indexed_sum {C : Cat} {I : Type} (P : I → C)
    `{HC : !HasColimit C (DiscreteF P)}
  : is_sum (P := P) ι∐[P].
Proof.
  intros B f. exists ∐⟨f⟩.
  refine {|this := indexed_coproduct_β f; that := _|}.
  intros g E. apply indexed_coproduct_hom_ext.
  intro n. rewrite indexed_coproduct_β. apply E.
Defined.

Lemma sum_ext {C : Cat} {I : Type} {P : I → C} {W : C}
    {i : ∀ n, Hom (P n) W} (S : is_sum (P := P) i)
    {B : C} {f g : Hom W B}
    (E : ∀ n, f ∘ i n ≈ g ∘ i n)
  : f ≈ g.
Proof.
  pose (u := S B (λ n, g ∘ i n)).
  transitivity u.1; [exact (that u.2 f E) |].
  symmetry. apply (that u.2). intro n. reflexivity.
Qed.

(** Changing each leg by the specified hom equality preserves
    the same selected mediator. *)

(** 按指定 Hom 相等替换每条注入，保持原来的选定中介。 *)

Definition sum_equiv {C : Cat} {I : Type} {P : I → C} {W : C}
    {i j : ∀ n, Hom (P n) W} (E : ∀ n, i n ≈ j n)
    (S : is_sum (P := P) i) : is_sum (P := P) j.
Proof.
  intros B f. pose (u := S B f).
  exists u.1. refine {|this := _; that := _|}.
  - intro n. rewrite <- E. exact (this u.2 n).
  - intros g H. apply (that u.2). intro n. rewrite E. apply H.
Defined.

(** ** Pointwise Descent

    If the legs of a family of natural transformations are coproduct
    injections at each object, componentwise descent is natural. *)

(** ** 逐点下降

    若一族自然变换在每个对象上的分量都是余积注入，则逐点下降具有自然性。 *)

Section Descent.
Context {C D : Cat} {I : Type} (P : I → Fct C D)
  (W : Fct C D) (i : ∀ n, P n ⇒ W)
  (S : ∀ X, is_sum (P := λ n, P n X) (λ n, i n X)).

Definition pointwise_sum
  : is_sum (C := FctCat C D) (P := P) (W := W) i.
Proof.
  intros B f. pose (h := λ X, S X (B X) (λ n, f n X)).
  assert (E : ∀ X n, (h X).1 ∘ i n X ≈ f n X).
  { intros X n. exact (this (h X).2 n). }
  unshelve eexists.
  - refine (MakeNat {|nt X := (h X).1|} {|nat_naturality := _|}).
    intros X Y g. apply (sum_ext (S X)). intro n.
    rewrite !comp_assoc, <- (nat_naturality (i n)), <- comp_assoc, !E.
    exact (nat_naturality (f n) g).
  - refine {|this := _; that := _|}.
    + intros n X. exact (E X n).
    + intros g H X. apply (that (h X).2). intro n. exact (H n X).
Defined.

End Descent.

(** ** Construction from Chosen Components

    Choose only the coproducts actually used by the diagram.
    Maps between them are obtained by the injection equations. *)

(** ** 由选定分量构造

    只选取图式实际使用的余积。它们之间的映射由注入等式给出。 *)

Section Assembly.
Context {C D : Cat} {I : Type} (P : I → Fct C D)
  (HC : ∀ X, HasColimit D (DiscreteF (λ n, P n X))).
Local Existing Instance HC.

Let B (X : C) (n : I) := P n X.

Definition sum_fct_map {X Y : C} (f : Hom X Y)
  : Hom ∐[B X] ∐[B Y]
  := ∐⟨λ n, ι∐[B Y] n ∘ fmap (P n) f⟩.

Lemma sum_fct_map_β {X Y : C} (f : Hom X Y) (n : I)
  : sum_fct_map f ∘ ι∐[B X] n ≈ ι∐[B Y] n ∘ fmap (P n) f.
Proof.
  exact (indexed_coproduct_β (D := B X)
    (λ k, ι∐[B Y] k ∘ fmap (P k) f) n).
Qed.

Program Definition SumF : Fct C D
  := MakeFct
    {|fobj X := ∐[B X]
    ; fmap X Y f := sum_fct_map f
    ; isFct :=
        {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros f g E. apply indexed_copair_proper. intro n.
  rewrite E. reflexivity.
Qed.
Next Obligation.
  apply indexed_coproduct_hom_ext. intro n.
  rewrite sum_fct_map_β, fmap_id, comp_id_l. apply comp_id_r.
Qed.
Next Obligation.
  apply indexed_coproduct_hom_ext. intro n.
  rewrite comp_assoc, !sum_fct_map_β, fmap_comp.
  etransitivity; [symmetry; apply comp_assoc |].
  etransitivity; [| apply comp_assoc]. apply comp_proper; [| reflexivity].
  symmetry. apply sum_fct_map_β.
Qed.

Program Definition SumInjN (n : I) : P n ⇒ SumF
  := MakeNat {|nt X := ι∐[B X] n|} {|nat_naturality := _|}.
Next Obligation. symmetry. apply sum_fct_map_β. Qed.

Definition sum_fct_components (X : C)
  : is_sum (P := B X) (W := SumF X) (λ n, SumInjN n X)
  := indexed_sum (B X).

End Assembly.
