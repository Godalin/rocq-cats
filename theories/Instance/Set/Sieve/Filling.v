From Cats Require Export
  Instance.Set.Sieve.Core.
From Cats Require Import
  Cat.Functor.FiniteProducts
  Instance.Set.Product.

(** * Filling Sieves under Retractions and Products

    A filler extends one actual sieve map by a representable. Work with
    its retained element and restriction equation. Postcomposition maps
    these witnesses; a retraction transports existence and uniqueness.
    Componentwise products use the same argument for both projections. *)

(** * 收缩与积下的筛填充

    填充将实际筛映射延拓到可表预层。使用保留的元素及其限制方程：后复合
    映射这些见证，收缩运输存在性及唯一性，逐分量的积对两条投影使用同一论证。 *)

(** Restriction to the entire sieve is the filler equation. *)

(** 到整个筛的限制就是填充方程。 *)

Definition is_sieve_filler@{u p +} {C : Cat} {A : C}
    (S : Sieve C A) {P : Fct (C^op) SetCat@{u p _ _ _ _ _}}
    (h : SievePsh S ⇒ P) (x : P A)
  : Type
  := x↾Sv[P; S] ≈N h.

(** ** Postcomposition and Specified Retractions

    Fix a sieve and two presheaves at independent value/equality sizes.
    All matching maps and their membership witnesses stay at native sizes.
    A retraction equation below is natural equality, not a homotopy. *)

(** ** 后复合与指定收缩

    固定筛及值／相等大小独立的两个预层。匹配映射及其隶属见证保留原生大小。
    下文的收缩方程是自然相等，不是同伦。 *)

Section MapFillers.
Universes u p.
Context {C : Cat} {A : C} (S : Sieve C A)
    {P Q : Fct (C^op) SetCat@{u p _ _ _ _ _}}.

(** Naturality commutes with restricting an element to a sieve. *)

(** 自然性使元素到筛的限制与映射相交换。 *)

Lemma sieve_restrict_natural (α : P ⇒ Q) (x : P A)
  : (α A x)↾Sv[Q; S] ≈N (α ∘Nv x↾Sv[P; S]).
Proof. intros B a. symmetry. exact (nat_naturality α (lower a).1 x). Qed.

(** Map one retained filler, without imposing any law on a filling choice. *)

(** 映射一份保留填充，不对填充选择要求任何定律。 *)

Program Definition sieve_filler_map (α : P ⇒ Q) {h : SievePsh S ⇒ P}
    (F : ∃ x : P A, is_sieve_filler S h x)
  : ∃ y : Q A, is_sieve_filler S (α ∘Nv h) y
  := (α A F.1; _).
Next Obligation.
  intros B a. transitivity (α B (F.1↾Sv[P; S] B a)).
  - exact (sieve_restrict_natural α F.1 B a).
  - exact (@func_proper _ _ (α B) _ _ (F.2 B a)).
Qed.

End MapFillers.

(** ** Retraction Fibers

    Keep a sieve, two presheaves and maps whose composite on the target
    is naturally equal to its identity. This one equation suffices. *)

(** ** 收缩纤维

    保留一个筛、两个预层及在目标上复合后自然等于恒等的映射，只需这一条方程。 *)

Section Retractions.
Universes u p.
Context {C : Cat} {A : C} (S : Sieve C A)
    {P Q : Fct (C^op) SetCat@{u p _ _ _ _ _}}
    (r : P ⇒ Q) (s : Q ⇒ P) (R : (r ∘Nv s) ≈N IdN).

(** Pull the matching map back, use its supplied filler, then retract.
    The first projection computes without inspecting the retraction law. *)

(** 拉回匹配映射，使用其给定填充，再收缩。第一投影的计算不检查收缩律。 *)

Program Definition sieve_filler_retract (h : SievePsh S ⇒ Q)
    (F : ∃ x : P A, is_sieve_filler S (s ∘Nv h) x)
  : ∃ y : Q A, is_sieve_filler S h y
  := (r A F.1; _).
Next Obligation.
  intros B a. transitivity ((r ∘Nv (s ∘Nv h)) B a).
  - exact ((sieve_filler_map S r F).2 B a).
  - exact (R B (h B a)).
Qed.

(** Unique source fibers give unique target fibers. Only the displayed
    retraction equation is needed; no inverse equation on P is assumed. *)

(** 源的唯一纤维给出目标的唯一纤维。只需展示的收缩方程，不要求 P 上的另一条
    互逆方程。 *)

Program Definition sieve_unique_filler_retract
    (U : ∀ h : SievePsh S ⇒ P, ∃ x : P A,
      is_unique (R := carrier_equiv (P A)) (is_sieve_filler S h) x)
    (h : SievePsh S ⇒ Q)
  : ∃ y : Q A,
      is_unique (R := carrier_equiv (Q A)) (is_sieve_filler S h) y
  := (r A (U (s ∘Nv h)).1; {|this := _; that := _|}).
Next Obligation.
  exact ((sieve_filler_retract h
    ((U (s ∘Nv h)).1; this (U (s ∘Nv h)).2)).2).
Qed.
Next Obligation.
  transitivity (r A (s A y)).
  - symmetry. exact (R A y).
  - apply (@func_proper _ _ (r A)). apply (that (U (s ∘Nv h)).2).
    exact ((sieve_filler_map S s (y; X)).2).
Qed.

End Retractions.

(** ** Componentwise Products

    Fix two presheaves and the standard setoid products. Each projection
    of a matching map is filled using its own independently supplied
    witness. No comparison or respectfulness of the choices is assumed. *)

(** ** 逐分量的积

    固定两个预层及标准广集积。匹配映射的每条投影使用各自独立给定的见证填充，
    不要求比较选择，也不要求选择保持相等。 *)

Section Products.
Universes u p.
Context {C : Cat} {A : C} (S : Sieve C A)
    {P Q : Fct (C^op) SetCat@{u p _ _ _ _ _}}.

Let PQ := @PointwiseProductF _ _ SetCat_HasProduct P Q.

(** Pair the selected component fillers. Restriction acts componentwise. *)

(** 配对选定的分量填充，限制逐分量作用。 *)

Program Definition sieve_filler_pair (h : SievePsh S ⇒ PQ)
    (F : ∃ x : P A, is_sieve_filler S (PointwiseFstN (C^op) SetCat P Q ∘Nv h) x)
    (G : ∃ y : Q A, is_sieve_filler S (PointwiseSndN (C^op) SetCat P Q ∘Nv h) y)
  : ∃ z : PQ A, is_sieve_filler S h z
  := ((F.1, G.1); _).
Next Obligation.
  intros B a.
  pose proof (F.2 B a) as HF. pose proof (G.2 B a) as HG.
  change (fmap P (lower a).1 F.1 ≈S fst (h B a)) in HF.
  change (fmap Q (lower a).1 G.1 ≈S snd (h B a)) in HG.
  destruct (h B a) as [x y].
  change (fmap P (lower a).1 F.1 ≈S x ∧ fmap Q (lower a).1 G.1 ≈S y).
  split; [exact HF | exact HG].
Qed.

(** Uniqueness is proved by the two component uniqueness laws, keeping
    both source selections and their computational elements unchanged. *)

(** 由两条分量唯一性律证明唯一性，保留两份源选择及其计算元素。 *)

Program Definition sieve_unique_filler_pair
    (U : ∀ h : SievePsh S ⇒ P, ∃ x : P A,
      is_unique (R := carrier_equiv (P A)) (is_sieve_filler S h) x)
    (V : ∀ h : SievePsh S ⇒ Q, ∃ y : Q A,
      is_unique (R := carrier_equiv (Q A)) (is_sieve_filler S h) y)
    (h : SievePsh S ⇒ PQ)
  : ∃ z : PQ A,
      is_unique (R := carrier_equiv (PQ A)) (is_sieve_filler S h) z
  := (((U (PointwiseFstN (C^op) SetCat P Q ∘Nv h)).1,
        (V (PointwiseSndN (C^op) SetCat P Q ∘Nv h)).1); {|this := _; that := _|}).
Next Obligation.
  exact ((sieve_filler_pair h
    ((U (PointwiseFstN (C^op) SetCat P Q ∘Nv h)).1;
      this (U (PointwiseFstN (C^op) SetCat P Q ∘Nv h)).2)
    ((V (PointwiseSndN (C^op) SetCat P Q ∘Nv h)).1;
      this (V (PointwiseSndN (C^op) SetCat P Q ∘Nv h)).2)).2).
Qed.
Next Obligation.
  destruct y as [x y]. split.
  - apply (that (U (PointwiseFstN (C^op) SetCat P Q ∘Nv h)).2).
    intros B a.
    exact (@func_proper _ _ (PointwiseFstN (C^op) SetCat P Q B) _ _ (X B a)).
  - apply (that (V (PointwiseSndN (C^op) SetCat P Q ∘Nv h)).2).
    intros B a.
    exact (@func_proper _ _ (PointwiseSndN (C^op) SetCat P Q B) _ _ (X B a)).
Qed.

End Products.
