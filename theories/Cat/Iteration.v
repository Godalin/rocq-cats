From Stdlib Require Import Arith.PeanoNat.
From Cats Require Export Cat.Core.

(** * Iterating an Endomorphism

    Use the category's original identity and composition. No chosen
    structure, inverse or relation between Hom universes is required. *)

(** * 自态射迭代

    使用范畴原有恒等与复合，无需选定结构、逆或 Hom 宇宙间的次序关系。 *)

(** The zeroth iterate is the original identity; each successor composes
    the supplied endomorphism on the left. Both computations are transparent. *)

(** 零次迭代为原恒等；每个后继在左侧复合给定自态射，两种计算均透明。 *)

Definition EndIterate {C : Cat} {X : C} (a : Hom X X) (n : nat) : Hom X X
  := Nat.iter n (fun f => a ∘ f) id[X].

(** Iteration respects the specified arrow equality, by composition's
    existing respectfulness; no additional evidence is requested. *)

(** 迭代通过复合已有的保相等性保持指定态射相等，无需额外证据。 *)

Global Instance end_iterate_proper {C : Cat} {X : C}
  : Proper (HomEq ==> eq ==> HomEq) (@EndIterate C X).
Proof.
  intros a b E n m H. subst m. induction n as [|n IH]; [reflexivity |].
  change (a ∘ EndIterate a n ≈ b ∘ EndIterate b n).
  apply comp_proper; [exact E | exact IH].
Qed.

(** A given arrow intertwining two endomorphisms intertwines every iterate.
    The source and target objects may differ; no invertibility is assumed. *)

(** 交织两个自态射的给定箭头也交织每次迭代；源对象与目标对象可以不同，
    不假设可逆性。 *)

Lemma end_iterate_intertwine {C : Cat} {X Y : C} (a : Hom X X) (b : Hom Y Y)
  (h : Hom X Y) (E : h ∘ a ≈ b ∘ h) n
  : h ∘ EndIterate a n ≈ EndIterate b n ∘ h.
Proof.
  induction n as [|n IH].
  - change (h ∘ id[X] ≈ id[Y] ∘ h).
    rewrite comp_id_l, comp_id_r. reflexivity.
  - change (h ∘ (a ∘ EndIterate a n) ≈ (b ∘ EndIterate b n) ∘ h).
    rewrite <- comp_assoc, E, comp_assoc, IH, <- comp_assoc. reflexivity.
Qed.
