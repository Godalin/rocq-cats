From Cats Require Export Cat.Core.

(** * Categories with Object Equality

    An equality of objects acts on arrows by changing their endpoints.
    The comparison for a loop must be the identity. This excludes
    arbitrary automorphisms but allows many witnesses of the same equality. *)

(** * 带对象相等的范畴

    对象相等通过改变端点作用于箭头。环路的比较箭头必须等于恒等，
    因而不能任取自同构，但允许同一相等有多个见证。 *)

Minks.Mixin IsObEq (C : Cat) (R : crelation C)
    (cmp : ∀ X Y, R X Y → Hom X Y)
  :=
  { ObEq_Equivalence :: Equivalence R
  ; ob_eq_hom_id X (p : R X X) : cmp X X p ≈ id
  ; ob_eq_hom_comp X Y Z (p : R X Y) (q : R Y Z) (r : R X Z)
    : cmp X Z r ≈ cmp Y Z q ∘ cmp X Y p
  }.

(** Choose both the object relation and its coherent action. *)

(** 选取对象关系及其相干作用。 *)

Minks.Mixin HasObEq (C : Cat)
  :=
  { ObEq : crelation C
  ; ob_eq_hom : ∀ X Y, ObEq X Y → Hom X Y
  ; isObEq :: IsObEq C ObEq ob_eq_hom
  }.

Arguments ObEq {_ _} _ _.
Arguments ob_eq_hom {_ _ _ _} _.

Infix "≈₀" := ObEq
  (at level 70, no associativity)
  : ob_scope.

(** Bundle a category with this additional choice. *)

(** 将范畴与这份额外选择一起打包。 *)

Minks.Struct EqCat
  over category : Cat
  with  hasObEq as hasObEq : HasObEq.

(** The setoid of objects uses the chosen relation. *)

(** 对象广集使用所选的关系。 *)

Definition ObSet (C : Cat) `{E : !HasObEq C}
  : SetC
  :=
  {|carrier := C
  ; carrier_equiv := ObEq
  ; carrier_setoid := ObEq_Equivalence
  |}.

(** ** Transport for Fixed Comparison Arrows

    Given a coherent action, transport is independent of witnesses and
    preserves composition even when the intermediate object changes. *)

(** ** 固定比较箭头下的运输

    给定相干作用，运输与相等见证的选取无关，即使改变中间对象也保持复合。 *)

Section Transport.
Context {C : Cat} {R : crelation C}
  {cmp : ∀ X Y, R X Y → Hom X Y} `{S : !IsObEq C R cmp}.

(** Equality witnesses need not be equal. Only their action is equivalent. *)

(** 相等见证本身不必相等，只要求其作用等价。 *)

Theorem ob_eq_hom_unique {X Y : C}
    (p q : R X Y)
  : cmp X Y p ≈ cmp X Y q.
Proof.
  transitivity (cmp X Y q ∘ cmp X X (reflexivity X)).
  - apply ob_eq_hom_comp.
  - transitivity (cmp X Y q ∘ id[X]).
    + apply comp_proper; [reflexivity | apply ob_eq_hom_id].
    + apply comp_id_r.
Qed.

(** The comparison for an object equality is invertible. *)

(** 对象相等的比较箭头可逆。 *)

Definition ob_eq_hom_iso {X Y : C}
    (p : R X Y)
  : is_iso (cmp X Y p).
Proof.
  exists (cmp Y X (symmetry p)). split;
    unfold is_linv_of, is_rinv_of.
  - transitivity (cmp X X (reflexivity X)).
    + symmetry. apply ob_eq_hom_comp.
    + apply ob_eq_hom_id.
  - transitivity (cmp Y Y (reflexivity Y)).
    + symmetry. apply ob_eq_hom_comp.
    + apply ob_eq_hom_id.
Defined.

(** ** Transport of Arrow Endpoints *)

(** ** 箭头端点的运输 *)

(** Change both endpoints of an arrow using designated object equalities. *)

(** 用指定对象相等改变箭头的两个端点。 *)

Definition hom_transport {X X' Y Y' : C}
    (p : R X X') (q : R Y Y') (α : Hom X Y)
  : Hom X' Y'
  := cmp Y Y' q ∘ (α ∘ cmp X' X (symmetry p)).

Local Notation "α '⟦' p ',' q '⟧₀'" := (hom_transport p q α)
  (at level 1, left associativity)
  : hom_scope.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance hom_transport_proper {X X' Y Y' : C}
    (p : R X X') (q : R Y Y')
  : Proper (HomEq ==> HomEq) (hom_transport p q).
Proof.
  intros α β H. unfold hom_transport.
  apply comp_proper; [reflexivity |].
  apply comp_proper; [exact H | reflexivity].
Qed.

(** Changing equality witnesses leaves the resulting action equal. *)

(** 改变相等见证后，所得作用仍然相等。 *)

Theorem hom_transport_witness_independent {X X' Y Y' : C}
    (p p' : R X X') (q q' : R Y Y') (α : Hom X Y)
  : α⟦p, q⟧₀ ≈ α⟦p', q'⟧₀.
Proof.
  unfold hom_transport. apply comp_proper.
  - apply ob_eq_hom_unique.
  - apply comp_proper; [reflexivity | apply ob_eq_hom_unique].
Qed.

(** Transport along loops leaves each arrow unchanged. *)

(** 沿环路运输保持箭头不变。 *)

Theorem hom_transport_id {X Y : C}
    (p : R X X) (q : R Y Y) (α : Hom X Y)
  : α⟦p, q⟧₀ ≈ α.
Proof.
  unfold hom_transport. rewrite !ob_eq_hom_id.
  rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

(** Consecutive changes of endpoints compose. *)

(** 两次连续改变端点等价于一次改变。 *)

Theorem hom_transport_trans {X X' X'' Y Y' Y'' : C}
    (p : R X X') (p' : R X' X'') (r : R X X'')
    (q : R Y Y') (q' : R Y' Y'') (s : R Y Y'')
    (α : Hom X Y)
  : α⟦p, q⟧₀⟦p', q'⟧₀ ≈ α⟦r, s⟧₀.
Proof.
  unfold hom_transport. symmetry.
  transitivity ((cmp Y' Y'' q' ∘ cmp Y Y' q) ∘
    (α ∘ (cmp X' X (symmetry p) ∘ cmp X'' X' (symmetry p')))).
  - apply comp_proper.
    + apply ob_eq_hom_comp.
    + apply comp_proper; [reflexivity | apply ob_eq_hom_comp].
  - rewrite !comp_assoc. reflexivity.
Qed.

(** Transporting along inverse endpoint equalities recovers the arrow. *)

(** 沿逆端点相等运输，恢复原箭头。 *)

Theorem hom_transport_inv {X X' Y Y' : C}
    (p : R X X') (q : R Y Y') (α : Hom X Y)
  : α⟦p, q⟧₀⟦symmetry p, symmetry q⟧₀ ≈ α.
Proof.
  transitivity (α⟦reflexivity X, reflexivity Y⟧₀).
  - apply hom_transport_trans.
  - apply hom_transport_id.
Qed.

(** Compatibility with composition for [hom_transport]. *)

(** [hom_transport] 与复合的相容性。 *)

Theorem hom_transport_comp {X X' Y Y' Z Z' : C}
    (p : R X X') (q : R Y Y') (r : R Z Z')
    (β : Hom Y Z) (α : Hom X Y)
  : (β ∘ α)⟦p, r⟧₀ ≈ β⟦q, r⟧₀ ∘ α⟦p, q⟧₀.
Proof.
  unfold hom_transport. symmetry. rewrite !comp_assoc.
  rewrite <- (comp_assoc (cmp Y' Y (symmetry q)) (cmp Y Y' q)
    (α ∘ cmp X' X (symmetry p))).
  pose proof (fst (ob_eq_hom_iso q).2) as Hq.
  change (cmp Y' Y (symmetry q) ∘ cmp Y Y' q ≈ id[Y]) in Hq.
  rewrite Hq, comp_id_l. reflexivity.
Qed.

(** Transporting an identity along equal endpoints gives an identity. *)

(** 沿相同的端点变化运输恒等箭头得到恒等箭头。 *)

Theorem hom_transport_identity {X Y : C} (p : R X Y)
  : id[X]⟦p, p⟧₀ ≈ id[Y].
Proof.
  unfold hom_transport. rewrite comp_id_l.
  exact (snd (ob_eq_hom_iso p).2).
Qed.

End Transport.

Notation "α '⟦' p ',' q '⟧₀'" := (hom_transport p q α)
  (at level 1, left associativity)
  : hom_scope.
