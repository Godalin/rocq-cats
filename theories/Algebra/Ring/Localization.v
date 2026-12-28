From Cats.Algebra.Ring Require Export Quotient Radical.

#[local]
Open Scope algebra_scope.

#[local]
Open Scope ring_scope.

(** * Localization of a Commutative Ring

    A monoid map [d] supplies the denominators. Two fractions
    agree when some further denominator equalizes their cross
    products. No cancellation or test for zero is needed. *)

(** * 交换环的局部化

    用幺半群同态 [d] 给出分母。两个分式相等是指存在另一个
    分母，乘上它以后交叉乘积相等。不要求消去律或判零。 *)

Section Fractions.
Context {R : CommRing} {M : Monoid} (d : MonoidMap M R).
Let F := (R * M)%type.

Definition fraction_eq (x y : F)
  := ∃ k : M, (fst x ⋅ d (snd y)) ⋅ d k
    ≈S (fst y ⋅ d (snd x)) ⋅ d k.

(** In right-associated products, move the requested factor
    to the front, leaving the other factors in order. *)

(** 在右结合的乘积中把所需因子移到最前，保持其余顺序。 *)

Local Ltac bring x :=
  lazymatch goal with
  | |- (bop x _) ≈S _ => reflexivity
  | |- (bop _ x) ≈S _ => apply comm
  | |- (bop _ _) ≈S _ =>
    etransitivity;
    [ apply bop_proper; [reflexivity | bring x] | apply comm_l ]
  end.

Local Ltac permute :=
  first [ reflexivity
        | lazymatch goal with
          | |- _ ≈S (bop ?x _) =>
            etransitivity; [bring x |];
            apply bop_proper; [reflexivity | permute]
          end ].

Local Ltac factors := repeat rewrite assoc; permute.

Lemma fraction_trans (x y z : F)
  : fraction_eq x y → fraction_eq y z → fraction_eq x z.
Proof.
  destruct x as [a s], y as [b t], z as [c u].
  intros [i h] [j k]. exists (t ⋅ i ⋅ j)%alg.
  cbn [fst snd] in *. rewrite !map_bop.
  transitivity (((a ⋅ d t) ⋅ d i) ⋅ (d u ⋅ d j)).
  - factors.
  - rewrite h.
    transitivity (((b ⋅ d u) ⋅ d j) ⋅ (d s ⋅ d i)).
    + factors.
    + rewrite k. factors.
Qed.

#[program]
Definition FractionS
  : SetC
  := MakeSetC F {|set_equiv := fraction_eq|}.
Next Obligation.
  split.
  - intro x. exists 1%alg. reflexivity.
  - intros x y [i h]. exists i. symmetry. exact h.
  - exact fraction_trans.
Qed.

(** Cross multiplication suffices for equality. *)

(** 交叉乘积相等足以推出分式相等。 *)

Lemma fraction_cross (a b : R) (s t : M)
    (h : a ⋅ d t ≈S b ⋅ d s)
  : fraction_eq (a,s) (b,t).
Proof.
  exists 1%alg. cbn [fst snd]. rewrite h. reflexivity.
Qed.

Definition fraction_mul (x y : F)
  : F
  := (fst x ⋅ fst y, (snd x ⋅ snd y)%alg).

Definition fraction_add (x y : F)
  : F
  := (fst x ⋅ d (snd y) + fst y ⋅ d (snd x),
      (snd x ⋅ snd y)%alg).

Local Ltac cross :=
  apply fraction_cross; cbn [fraction_mul fraction_add fst snd].

Lemma fraction_mul_comm (x y : F)
  : fraction_eq (fraction_mul x y) (fraction_mul y x).
Proof.
  cross. rewrite !map_bop. factors.
Qed.

Lemma fraction_add_comm (x y : F)
  : fraction_eq (fraction_add x y) (fraction_add y x).
Proof.
  cross. rewrite !map_bop.
  apply bop_proper; apply comm.
Qed.

(** For a fixed second fraction the original multiplier
    still witnesses equality, for both operations. *)

(** 固定第二个分式，原来的分母见证对两种运算仍然有效。 *)

Lemma fraction_mul_compat (x y z : F) (h : fraction_eq x y)
  : fraction_eq (fraction_mul x z) (fraction_mul y z).
Proof.
  destruct h as [i h]. exists i.
  cbn [fraction_mul fst snd]. rewrite !map_bop.
  transitivity (((fst x ⋅ d (snd y)) ⋅ d i)
    ⋅ (fst z ⋅ d (snd z))).
  - factors.
  - rewrite h. factors.
Qed.

Lemma fraction_add_compat (x y z : F) (h : fraction_eq x y)
  : fraction_eq (fraction_add x z) (fraction_add y z).
Proof.
  destruct h as [i h]. exists i.
  cbn [fraction_add fst snd]. rewrite !map_bop, !mul_add_r.
  apply bop_proper; [|factors].
  transitivity (((fst x ⋅ d (snd y)) ⋅ d i)
    ⋅ (d (snd z) ⋅ d (snd z))).
  - factors.
  - rewrite h. factors.
Qed.

Lemma fraction_proper (op : F → F → F)
    (c : ∀ x y, fraction_eq (op x y) (op y x))
    (p : ∀ x y z, fraction_eq x y → fraction_eq (op x z) (op y z))
  : Proper (fraction_eq ==> fraction_eq ==> fraction_eq) op.
Proof.
  intros x y h u v k.
  eapply fraction_trans; [exact (p x y u h)|].
  eapply fraction_trans; [apply c|].
  eapply fraction_trans; [exact (p u v y k)|]. apply c.
Qed.

Local Lemma denominator_unit
  : d 1%alg ≈S (1 : R).
Proof. exact (map_unit (f := d)). Qed.

(** ** The Ring of Fractions

    After distributing, each ring law follows by permuting
    factors in the corresponding cross products. *)

(** ** 分式环

    展开分配律后，重排相应交叉乘积中的因子即可验证环公理。 *)

#[program]
Definition Localization
  : CommRing
  := MakeCommRing FractionS
    {|bop := fraction_mul
    ; bop_proper := fraction_proper _ fraction_mul_comm
        fraction_mul_compat
    |}
    {|assoc := _|}
    {|bop := fraction_add
    ; bop_proper := fraction_proper _ fraction_add_comm
        fraction_add_compat
    |}
    {|assoc := _|}
    {|bop_unit := (0, 1%alg)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    {|inv x := (- fst x, snd x)
    ; isInv :=
      {|inv_l := _
      ; inv_r := _
      |}
    |}
    {|comm := fraction_add_comm|}
    {|mul_add_l := _
    ; mul_add_r := _
    |}
    {|bop_unit := (1, 1%alg)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    {|comm := fraction_mul_comm|}.
Next Obligation.
  cross. rewrite !map_bop, !assoc. reflexivity.
Qed.
Next Obligation.
  cross. rewrite !map_bop, !mul_add_r, !assoc.
  apply bop_proper; [factors|].
  apply bop_proper; factors.
Qed.
Next Obligation.
  destruct x. cross. rewrite map_bop, mul_zero_l.
  rewrite denominator_unit, !unit_l, unit_r. reflexivity.
Qed.
Next Obligation.
  destruct x. cross. rewrite map_bop, mul_zero_l.
  rewrite denominator_unit, !unit_r. reflexivity.
Qed.
Next Obligation.
  destruct x as [a s]. cross.
  rewrite (neg_mul a (d s)), inv_l, !mul_zero_l.
  reflexivity.
Qed.
Next Obligation.
  destruct x as [a s]. cross.
  rewrite (neg_mul a (d s)), inv_r, !mul_zero_l.
  reflexivity.
Qed.
Next Obligation.
  cross.
  rewrite !map_bop, mul_add_l, !mul_add_r.
  apply bop_proper; factors.
Qed.
Next Obligation.
  cross. rewrite !map_bop, !mul_add_r.
  apply bop_proper; factors.
Qed.
Next Obligation.
  destruct x. cross.
  rewrite map_bop, denominator_unit, !unit_l. reflexivity.
Qed.
Next Obligation.
  destruct x. cross.
  rewrite map_bop, denominator_unit, !unit_r. reflexivity.
Qed.

End Fractions.

(** ** The Localization Map

    An element goes to the fraction over one. The fraction
    with numerator one gives an inverse to each denominator. *)

(** ** 局部化映射

    元素映到分母为一的分式。分子为一的分式给出各分母的逆。 *)

Section Inversion.
Context {R : CommRing} {M : Monoid} (d : MonoidMap M R).

Local Ltac clear_fraction :=
  apply (fraction_cross d); cbn [fraction_mul fraction_add fst snd].

#[program]
Definition LocalizationMap
  : RingMap R (Localization d)
  := MakeRingMap (MakeFunS_resp {|resp_func x := (x, 1%alg)|})
    {|map_bop := _|} {|map_unit := _|} {|map_bop := _|}.
Next Obligation.
  intros x y h. clear_fraction.
  rewrite h. reflexivity.
Qed.
Next Obligation.
  clear_fraction.
  rewrite (unit_l (1%alg : M)). reflexivity.
Qed.
Next Obligation. clear_fraction. reflexivity. Qed.
Next Obligation.
  change (fraction_eq d (x + y, 1%alg)
    (fraction_add d (x, 1%alg) (y, 1%alg))).
  clear_fraction.
  rewrite (unit_l (1%alg : M)), (denominator_unit d).
  rewrite !unit_r. reflexivity.
Qed.

Definition reciprocal (s : M)
  : Localization d
  := (1, s).

Lemma reciprocal_mul (s : M)
  : LocalizationMap (d s) ⋅ reciprocal s ≈S 1.
Proof.
  clear_fraction.
  rewrite unit_r, (unit_l s), unit_l, (denominator_unit d).
  apply unit_r.
Qed.

Lemma fraction_rep (x : Localization d)
  : x ≈S LocalizationMap (fst x) ⋅ reciprocal (snd x).
Proof.
  destruct x. clear_fraction.
  rewrite !unit_l, !unit_r. reflexivity.
Qed.

End Inversion.

(** The kernel consists of elements killed by some denominator. *)

(** 核由被某个分母消去的元素组成。 *)

Lemma LocalizationMap_zero {R : CommRing} {M : Monoid}
    (d : MonoidMap M R) (a : R)
  : LocalizationMap d a ≈S 0 ↔ ∃ s : M, a ⋅ d s ≈S 0.
Proof.
  change (fraction_eq d (a, 1%alg) (0, 1%alg) ↔
    ∃ s : M, a ⋅ d s ≈S 0).
  unfold fraction_eq. cbn [fst snd].
  split; intros [s h]; exists s.
  - rewrite (denominator_unit d), !unit_r, mul_zero_l in h.
    exact h.
  - rewrite (denominator_unit d), !unit_r, mul_zero_l. exact h.
Qed.

Lemma Localization_trivial {R : CommRing} {M : Monoid}
    (d : MonoidMap M R)
  : (1 : Localization d) ≈S 0 ↔ ∃ s, d s ≈S 0.
Proof.
  split.
  - intro e.
    destruct (fst (LocalizationMap_zero d 1) e) as [s h].
    exists s. rewrite unit_l in h. exact h.
  - intros [s h]. apply (snd (LocalizationMap_zero d 1)).
    exists s. rewrite unit_l. exact h.
Qed.

(** ** Universal Property

    Choose inverses to the images of the denominators.
    Clearing denominators proves that evaluation is respectful
    even if the original ring has zero divisors. *)

(** ** 泛性质

    给各分母的像选取逆元。清除分母即可证明求值保持相等，
    即使原环有零因子也成立。 *)

Section Evaluation.
Context {R S : CommRing} {M : Monoid} (d : MonoidMap M R)
  (f : RingMap R S) (u : M → S)
  (h : ∀ s, f (d s) ⋅ u s ≈S 1).

Let eval (x : Localization d) := f (fst x) ⋅ u (snd x).

Local Lemma cancel_denominator (s : M) (x y : S)
    (e : x ⋅ f (d s) ≈S y ⋅ f (d s))
  : x ≈S y.
Proof.
  transitivity ((x ⋅ f (d s)) ⋅ u s).
  - rewrite assoc, h, unit_r. reflexivity.
  - rewrite e, assoc, h, unit_r. reflexivity.
Qed.

Local Lemma eval_clear (a : R) (s : M)
  : eval (a,s) ⋅ f (d s) ≈S f a.
Proof.
  unfold eval. cbn [fst snd].
  rewrite assoc, (comm (u s)), h, unit_r. reflexivity.
Qed.

Local Lemma eval_proper
  : Proper ([≈S] ==> [≈S]) eval.
Proof.
  intros [a s] [b t] [k e]. cbn [fst snd] in e.
  apply (cancel_denominator s), (cancel_denominator t),
    (cancel_denominator k).
  rewrite (eval_clear a s), (assoc (eval (b,t))), (comm (f (d s))),
    <- (assoc (eval (b,t))), (eval_clear b t).
  rewrite <- !(map_bop (f := f)), e. reflexivity.
Qed.

(** Keep the input pairs intact until the preservation laws
    are stated in terms of evaluation. *)

(** 在用求值表达保持律之前，保留分式的分子与分母。 *)

#[local]
Obligation Tactic := idtac.

#[program]
Definition LocalizationExt
  : RingMap (Localization d) S
  := MakeRingMap
    (MakeFunS_resp
      {|resp_func := eval
      ; resp_proper := eval_proper
      |})
    {|map_bop := _|} {|map_unit := _|} {|map_bop := _|}.
Next Obligation.
  intros [a s] [b t].
  change (eval (a ⋅ b, (s ⋅ t)%alg) ≈S eval (a,s) ⋅ eval (b,t)).
  apply (cancel_denominator (s ⋅ t)%alg).
  rewrite eval_clear, (map_bop (f := d) s t),
    !(map_bop (f := f)).
  rewrite (interchange (M := S) (eval (a,s)) (eval (b,t))
    (f (d s)) (f (d t))), !eval_clear.
  reflexivity.
Qed.
Next Obligation.
  change (eval (1, 1%alg) ≈S 1).
  apply (cancel_denominator 1%alg).
  rewrite eval_clear, (denominator_unit d), unit_l. reflexivity.
Qed.
Next Obligation.
  intros [a s] [b t].
  change (eval (a ⋅ d t + b ⋅ d s, (s ⋅ t)%alg)
    ≈S eval (a,s) + eval (b,t)).
  apply (cancel_denominator (s ⋅ t)%alg).
  rewrite eval_clear, map_add, (map_bop (f := d) s t),
    !(map_bop (f := f)), mul_add_r.
  apply bop_proper.
  - rewrite <- assoc, eval_clear. reflexivity.
  - rewrite (comm (f (d s))), <- assoc, eval_clear. reflexivity.
Qed.

Lemma LocalizationExt_comp (a : R)
  : LocalizationExt (LocalizationMap d a) ≈S f a.
Proof.
  change (eval (a, 1%alg) ≈S f a).
  apply (cancel_denominator 1%alg).
  rewrite eval_clear, (denominator_unit d).
  symmetry. transitivity (f a ⋅ (1 : S)).
  - apply bop_proper; [reflexivity|exact (map_unit (f := f))].
  - apply unit_r.
Qed.

Lemma LocalizationExt_unique (g : RingMap (Localization d) S)
    (e : ∀ a, g (LocalizationMap d a) ≈S f a)
  : g ≈f LocalizationExt.
Proof.
  intros [a s]. change (g (a,s) ≈S eval (a,s)).
  apply (cancel_denominator s).
  rewrite eval_clear, <- (e (d s)), <- (map_bop (f := g)), <- e.
  apply (func_proper g).
  rewrite (fraction_rep d (a,s)).
  cbn [fst snd]. rewrite assoc, (comm (reciprocal d s)),
    (reciprocal_mul d s), unit_r. reflexivity.
Qed.

End Evaluation.

(** ** Primes Disjoint from the Denominators

    Primality cancels every denominator in a membership test.
    Consequently a fraction belongs to the extended prime
    exactly when its numerator belongs to the original prime. *)

(** ** 避开所有分母的素理想

    利用素性可在隶属条件中消去每个分母。因此分式属于扩张的
    素理想，当且仅当其分子属于原素理想。 *)

Section Disjoint.
Context {R : CommRing} {M : Monoid} (d : MonoidMap M R).

Definition avoids_all (P : PrimePoset R)
  := ∀ s, avoids (d s) P.

Definition DisjointPrimes
  : Poset
  := SubsetPoset (PrimePoset R) avoids_all.

Lemma prime_cancel (P : DisjointPrimes) (s : M) (a : R)
    (h : P.1 (a ⋅ d s))
  : P.1 a.
Proof.
  destruct (@prime_factor R P.1 _ a (d s) h) as [p|p].
  - exact p.
  - destruct (P.2 s p).
Qed.

Lemma numerator_transport (P : DisjointPrimes)
    (x y : Localization d) (e : x ≈S y)
    (p : P.1 (fst x))
  : P.1 (fst y).
Proof.
  destruct e as [k h].
  apply (prime_cancel P (snd x)), (prime_cancel P k).
  apply (fst (ideal_proper R P.1 _ _ h)).
  apply ideal_mul_r, ideal_mul_r. exact p.
Qed.

Definition LocalizePrime (P : DisjointPrimes)
  : PrimePoset (Localization d).
Proof.
  unshelve refine (PrimeIdealOfIdeal (Localization d)
    (MakeIdeal (Localization d)
      (λ x : Localization d, P.1 (fst x)) _ _) _).
  - constructor.
    + intros x y e. split.
      * exact (numerator_transport P x y e).
      * exact (numerator_transport P y x (symmetry e)).
    + exact (@subgroup_unit _ P.1 _).
    + intros x y p q.
      exact (@subgroup_bop _ P.1 _ _ _
        (ideal_mul_r (d (snd y)) _ p)
        (ideal_mul_r (d (snd x)) _ q)).
    + intros x p. exact (@subgroup_inv _ P.1 _ (fst x) p).
  - constructor.
    + intros x y p. exact (ideal_mul_l (fst x) (fst y) p).
    + intros x y p. exact (ideal_mul_r (fst x) (fst y) p).
  - constructor.
    + exact (avoids_one P.1).
    + intros x y. exact (@prime_factor R P.1 _ (fst x) (fst y)).
Defined.

Let L := Localization d.
Let j := LocalizationMap d.

Lemma LocalizationMap_avoids (Q : PrimePoset L)
  : avoids_all (ContractPrime (R := R) (S := L) j Q).
Proof.
  intros s h. apply (avoids_one Q).
  apply (fst (ideal_proper L Q _ _ (reciprocal_mul d s))).
  exact (ideal_mul_r (reciprocal d s) (j (d s)) h).
Qed.

Definition RestrictPrime (Q : PrimePoset L)
  : DisjointPrimes
  := (ContractPrime (R := R) (S := L) j Q;
      LocalizationMap_avoids Q).

Lemma LocalizePrime_monotone
  : is_monotone DisjointPrimes (PrimePoset L) LocalizePrime.
Proof. exact (λ _ _ h x, h (fst x)). Qed.

Lemma RestrictPrime_monotone
  : is_monotone (PrimePoset L) DisjointPrimes RestrictPrime.
Proof. exact (ContractPrime_monotone j). Qed.

Lemma LocalizePrime_restrict (Q : PrimePoset L)
  : LocalizePrime (RestrictPrime Q) ≈S Q.
Proof.
  split; intros x h.
  - change (Q (j (fst x))) in h.
    apply (snd (ideal_proper L Q _ _ (fraction_rep d x))).
    exact (ideal_mul_r _ _ h).
  - change (Q (j (fst x))).
    assert (e : x ⋅ j (d (snd x)) ≈S j (fst x)).
    { unfold j. rewrite (fraction_rep d x) at 1.
      rewrite assoc, (comm (reciprocal d (snd x))),
        (reciprocal_mul d (snd x)), unit_r. reflexivity. }
    apply (fst (ideal_proper L Q _ _ e)).
    exact (ideal_mul_r _ _ h).
Qed.

(** Contraction and extension are inverse order maps. *)

(** 收缩与扩张是互逆的保序映射。 *)

Definition Localization_prime_iso
  : PrimePoset L ≅[PosetCat] DisjointPrimes.
Proof.
  exists (monotone_resp RestrictPrime_monotone;
      RestrictPrime_monotone),
    (monotone_resp LocalizePrime_monotone; LocalizePrime_monotone).
  split.
  - exact LocalizePrime_restrict.
  - intro P. split; exact (λ _ p, p).
Defined.

End Disjoint.

(** ** Localization at One Element

    A prime avoids every power exactly when it avoids the
    generator. The zeroth power contributes no condition. *)

(** ** 在一个元素处局部化

    素理想避开某元素的全部幂，当且仅当它避开该元素。
    零次幂不增加条件。 *)

Section Principal.
Context {R : CommRing} (a : R).

Definition LocalizeAt
  : CommRing
  := Localization (PowersMap a).

Lemma avoids_powers (P : PrimePoset R)
  : avoids_all (PowersMap a) P ↔ avoids a P.
Proof.
  split.
  - intros h p. apply (h 1%nat).
    exact (snd (ideal_proper R P _ _ (PowersMap_one a)) p).
  - intros h n. change (avoids (power a n) P).
    induction n as [|n ih].
    + exact (avoids_one P).
    + exact (snd (avoids_mul a (power a n) P) (h, ih)).
Qed.

End Principal.

(** ** When the Localized Quotient Collapses

    A power in [I] supplies a denominator that vanishes in
    the quotient. Conversely, equality of one and zero after
    localization supplies just such a power. *)

(** ** 商环局部化何时退化为零环

    落在 [I] 中的幂给出在商环里为零的分母。反过来，局部化后
    一与零相等的见证恰好给出这样的幂。 *)

Section Collapse.
Context {R : CommRing} (I : Ideal R) (a : R).
Let Q := QuotientCommRing I.
Let b : Q := QuotientRingMap I a.
Let L := LocalizeAt b.

Lemma LocalizedQuotient_trivial
  : (1 : L) ≈S 0 ↔ Radical (R := R) I a.
Proof.
  split.
  - intro e.
    destruct (fst (Localization_trivial (PowersMap b)) e) as [n h].
    exists n. apply (fst (QuotientRingMap_kernel I _)).
    exact h.
  - intros [n h].
    apply (snd (Localization_trivial (PowersMap b))).
    exists n. exact (snd (QuotientRingMap_kernel I _) h).
Qed.

End Collapse.
