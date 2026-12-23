From Cats Require Export
  Cat.Profunctor.StrongMonoidal
  Cat.Monoidal.Free.
From Cats Require Import
  Cat.Core
  Cat.Profunctor.Compose.
From Cats.Set.Category Require Import Distribution.

Local Open Scope prof_scope.
Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * Countable Sums of Strong Profunctors

    The context action keeps the summand index. Composition distributes
    over these sums on either side by the pointwise coend theorem. *)

(** * 强 Profunctor 的可数余积

    上下文作用保持分支指标。由逐点余端定理，复合在两侧都对这些余积分配。 *)

Section Sums.
Universe u.
Context {C : Cat} (MC : HasMonoidal C).
Let K := @StrongProfCat _ MC.
Context (P : nat → @StrongProf@{u u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC).
Let B := λ n, StrongProfToFct (P n).
Let W := SetSumF B.
Let i := SetSumInjN B.

Program Definition SumContextN (Z : C) : W ⇒ ProfContext (MC := MC) W Z
  :=
  MakeNat {|nt '(a,b) := indexed_sum_case_resp (D := λ n, P n (a,b))
      (λ n, i n (Z ⊗ a, Z ⊗ b) ∘r
        prof_strength (S := StrongProf_hasProfStrength (P n)) Z)
  |} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [a b], Y as [c d], f as [f g].
  intros [n x].
  exact (@func_proper _ _ (i n (Z ⊗ c,Z ⊗ d)) _ _
    (prof_strength_natural
      (S := StrongProf_hasProfStrength (P n)) Z f g x)).
Qed.

Program Definition SumStrength : HasProfStrength (MC := MC) W
  := {|prof_strengthN := SumContextN|}.
Next Obligation.
  intros [n x].
  exact (@func_proper _ _ (i n (Z ⊗ X,W0 ⊗ Y)) _ _
    (prof_strength_context
      (HasProfStrength := StrongProf_hasProfStrength (P n))
      h X Y x)).
Qed.
Next Obligation.
  intros [n x].
  exact (@func_proper _ _ (i n (𝐈 ⊗ X,Y)) _ _
    (prof_strength_unit
      (HasProfStrength := StrongProf_hasProfStrength (P n)) X Y x)).
Qed.
Next Obligation.
  intros [n x].
  exact (@func_proper _ _ (i n ((Z ⊗ W0) ⊗ X,Z ⊗ (W0 ⊗ Y))) _ _
    (prof_strength_assoc
      (HasProfStrength := StrongProf_hasProfStrength (P n))
      Z W0 X Y x)).
Qed.

Definition SumStrongProf : @StrongProf _ MC := MakeStrongProf W SumStrength.

Definition strong_sum_inj (n : nat)
  : StrongProfHomS (MC := MC) (P n) SumStrongProf.
Proof.
  exists (i n). intros Z X Y x. reflexivity.
Defined.

End Sums.

(** ** Pointwise Descent and Composition

    Descent along a pointwise sum preserves strength because its square
    can be checked on each injection. For composition, only the coends
    of the given family are used. *)

(** ** 逐点下降和复合

    强度方块可在每个注入上检验，因此逐点余积的下降保持强度。
    复合只使用给定族的余端。 *)

Section Composition.
Universe u.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).
Let K := @StrongProfCat _ MC.
Let SM := StrongProfMonoidal MC HC.
Local Existing Instance SM.

Definition strong_sum_legs (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W)
  := ∀ q, is_sum (C := SetCat) (P := λ n, P n q) (W := W q)
      (λ n, (i n).1 q).

Definition strong_pointwise_sum (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : strong_sum_legs P W i)
  : is_sum (C := K) (P := P) (W := W) i.
Proof.
  intros B f.
  pose (h := pointwise_sum (λ n, StrongProfToFct (P n)) W
    (λ n, (i n).1) S B (λ n, (f n).1)).
  assert (H : is_prof_strength_hom (SP := StrongProf_hasProfStrength W)
    (SQ := StrongProf_hasProfStrength B) h.1).
  { intros Z X Y.
    apply (sum_ext (S (X,Y))). intro n. intros x.
    transitivity (h.1 (Z ⊗ X,Z ⊗ Y)
      ((i n).1 (Z ⊗ X,Z ⊗ Y) (pstrength[P n; Z] x))).
    - apply (@func_proper _ _ (h.1 (Z ⊗ X,Z ⊗ Y))).
      symmetry. exact ((i n).2 Z X Y x).
    - transitivity ((f n).1 (Z ⊗ X,Z ⊗ Y) (pstrength[P n; Z] x)).
      + exact (this h.2 n (Z ⊗ X,Z ⊗ Y) (pstrength[P n; Z] x)).
      + transitivity (pstrength[B; Z] ((f n).1 (X,Y) x)).
        * exact ((f n).2 Z X Y x).
        * apply (@func_proper _ _ (prof_strength
            (S := StrongProf_hasProfStrength B) Z (X := X) (Y := Y))).
          symmetry. exact (this h.2 n (X,Y) x). }
  exists (h.1; H). refine {|this := _; that := _|}.
  - exact (this h.2).
  - intros g G. exact (that h.2 g.1 G).
Defined.

Definition strong_sum_l (F : K) (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : strong_sum_legs P W i)
  : strong_sum_legs (λ n, F ⊗ P n) (F ⊗ W)
      (λ n, (id[F] ⊗ i n)%hom).
Proof.
  intros [a b].
  refine (sum_equiv (i := λ n, @ProfCompMapN C C C F F (P n) W
    (HC F (P n)) (HC F W) IdN (i n).1 (a,b)) _ _).
  - intro n. symmetry.
    exact (strong_prof_monoidal_map MC HC id[F] (i n) (a,b)).
  - refine (@coend_sum C SetCat nat (λ n, ProfCompKernel F (P n) a b)
      (ProfCompKernel F W a b)
      (λ n, @ProfCompInputN C C C F F (P n) W IdN (i n).1 a b) _
      (λ n, @hasProfCompCoend C C C F (P n) (HC F (P n)) a b)
      (@hasProfCompCoend C C C F W (HC F W) a b)).
    intros [x y]. exact (set_sum_r (S (a,y)) (F (x,b))).
Defined.

Definition strong_sum_r (G : K) (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : strong_sum_legs P W i)
  : strong_sum_legs (λ n, P n ⊗ G) (W ⊗ G)
      (λ n, (i n ⊗ id[G])%hom).
Proof.
  intros [a b].
  refine (sum_equiv (i := λ n, @ProfCompMapN C C C (P n) W G G
    (HC (P n) G) (HC W G) (i n).1 IdN (a,b)) _ _).
  - intro n. symmetry.
    exact (strong_prof_monoidal_map MC HC (i n) id[G] (a,b)).
  - refine (@coend_sum C SetCat nat (λ n, ProfCompKernel (P n) G a b)
      (ProfCompKernel W G a b)
      (λ n, @ProfCompInputN C C C (P n) W G G (i n).1 IdN a b) _
      (λ n, @hasProfCompCoend C C C (P n) G (HC (P n) G) a b)
      (@hasProfCompCoend C C C W G (HC W G) a b)).
    intros [x y]. exact (set_sum_l (S (x,b)) (G (a,y))).
Defined.

Definition StrongProfWords (F : K) : @HasWordSum K SM F.
Proof.
  pose (P := @TensorPower K SM F).
  pose (W := SumStrongProf MC P).
  pose (i := strong_sum_inj MC P).
  pose (S := set_sum_components (λ n, StrongProfToFct (P n))).
  pose (SL := strong_sum_l F P W i S).
  pose (SR := strong_sum_r W P W i S).
  refine {|words := W
          ; word_inj := i
          ; word_sum := strong_pointwise_sum P W i S
          ; word_sum_l := strong_pointwise_sum _ _ _ SL
          ; word_sum_r := strong_pointwise_sum _ _ _ SR
          ; word_sum_lr := strong_pointwise_sum _ _ _ (strong_sum_r W _ _ _ SL)
          ; word_sum_rr := strong_pointwise_sum _ _ _ (strong_sum_r W _ _ _ SR)
          |}.
Defined.

End Composition.
