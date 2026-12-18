From Cats Require Export
  Algebra.Monoid.Category
  Algebra.Monoid.Chain.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Shape.Ordinal
  Instance.Nat.Order.

#[local]
Open Scope nat_scope.
#[local]
Open Scope algebra_scope.

(** * Arrow Chains as Single-Object Diagrams *)

(** * 箭头链的单对象图式解释 *)

(** Pointwise equal arrow data give an identity-component natural
    isomorphism of single-object diagrams. This is only a sufficient
    condition for natural isomorphism, not a new functor equality. *)

(** 逐点相等的箭头数据给出分量为恒等的单对象图式自然同构。
    这只是自然同构的充分条件，不另定义函子相等。 *)

#[program]
Definition monoid_diagram_iso@{u p +}
    {M : Monoid@{u p _}}
    {J : Cat} (F G : Fct J B(M))
    (H : ∀ i j (f : (@Hom J) i j), fmap F f ≈S fmap G f)
  : F ≅N G
  := (MakeNat {|nt j := 1|} {|nat_naturality := _|}; _).
Next Obligation.
  change (1 ⋅ fmap F f ≈S fmap G f ⋅ 1).
  rewrite mul_unit_l, mul_unit_r.
  apply H.
Qed.
Next Obligation.
  intros j. exists 1.
  split; change (1 ⋅ 1 ≈S (1 : M));
    rewrite mul_unit_l; reflexivity.
Qed.

(** Interpret every ordered interval as its product in the arrow
    chain. The object map is constant; no
    equality between objects is needed. *)

(** 将每个有序区间解释为箭头链中的段积。对象映射为常映射，
    不需要比较对象。 *)

#[program]
Definition MonoidChainF@{u p +}
    {M : Monoid@{u p _}}
    {n : nat} (xs : M ^S n)
  : Fct [Ord n] B(M)
  := MakeFct
    {|fobj i := tt
    ; fmap i j f := xs⟦i, j⟧⋅
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g H. reflexivity.
Qed.
Next Obligation.
  exact (@monoid_segment_id M _ xs _).
Qed.
Next Obligation.
  apply (@monoid_segment_comp M); apply nat_le_to_le; assumption.
Qed.

(** Equal chains give naturally isomorphic diagrams. *)

(** 相等的箭头链给出自然同构的图式。 *)

#[global]
Instance MonoidChainF_proper@{u p +}
    {M : Monoid@{u p _}}
    {n : nat}
  : Proper (carrier_equiv (M ^S n) ==> NatIso) (@MonoidChainF M n).
Proof.
  intros xs ys H. apply monoid_diagram_iso. intros i j f.
  apply (@monoid_segment_proper M).
  - exact H.
  - reflexivity.
  - reflexivity.
Defined.

(** Chain substitution agrees with precomposition of the associated
    diagrams. The comparison uses the segment subdivision law. *)

(** 箭头链替换与对应图式的预复合相容；比较使用段积的细分定律。 *)

Definition monoid_chain_sub_iso@{u p +}
    {M : Monoid@{u p _}}
    {m n : nat} (f : Fct [Ord m] [Ord n]) (xs : M ^S n)
  : MonoidChainF xs[f]M ≅N (MonoidChainF xs ∘F f).
Proof.
  apply monoid_diagram_iso. intros i j a.
  apply (@monoid_segment_sub M).
  - exact (ordinal_fct_monotone f).
  - exact (nat_le_to_le a).
Defined.
