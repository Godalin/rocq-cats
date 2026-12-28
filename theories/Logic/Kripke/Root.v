From Cats.Logic.Kripke Require Export Morphism.

#[local]
Open Scope order_scope.

(** * Joining Two Branches below a Fresh Root

    Keep both orders, with no edges between branches.
    The new least world can see every world. The two
    inclusions are bounded morphisms because they add
    no successors to any old world. *)

(** * 添加公共根并拼接两支

    保留两个序，分支之间没有边。新加入的最小世界能看到
    所有世界。旧世界没有新增后继，因此两条嵌入都是有界态射。 *)

Section Root.
Context (P Q : Preorder).

Definition branch_leq (x y : option (P + Q))
  : Type
  := match x, y with
     | None, _ => unit
     | Some (inl a), Some (inl b) => a ≤ b
     | Some (inr a), Some (inr b) => a ≤ b
     | _, _ => Empty_set
     end.

Definition RootedSum
  : Poset.
Proof.
  refine (@PosetOfRelation _ branch_leq _). split.
  - intros [[x|x]|]; cbn; [reflexivity|reflexivity|exact tt].
  - intros [[x|x]|] [[y|y]|] [[z|z]|] a b; cbn in *;
      try exact tt; try solve [destruct a | destruct b].
    + exact (transitivity a b).
    + exact (transitivity a b).
Defined.

Definition root
  : RootedSum
  := None.

Definition branch_l
  : BoundedMorphism (PreorderFrame P) (PreorderFrame RootedSum).
Proof.
  unshelve refine (MakeBoundedMorphism
    (MakeFunS_resp {|resp_func x := Some (inl x)
                    ; resp_proper := _|}) _).
  - intros x y e. exact (leq_of_equiv x y e,
      leq_of_equiv y x (symmetry e)).
  - constructor.
    + exact (λ _ _ h, h).
    + intros x [[y|y]|] h; try solve [destruct h].
      exists y. exact (h, reflexivity _).
Defined.

Definition branch_r
  : BoundedMorphism (PreorderFrame Q) (PreorderFrame RootedSum).
Proof.
  unshelve refine (MakeBoundedMorphism
    (MakeFunS_resp {|resp_func x := Some (inr x)
                    ; resp_proper := _|}) _).
  - intros x y e. exact (leq_of_equiv x y e,
      leq_of_equiv y x (symmetry e)).
  - constructor.
    + exact (λ _ _ h, h).
    + intros x [[y|y]|] h; try solve [destruct h].
      exists y. exact (h, reflexivity _).
Defined.

(** Atoms retain the given valuations on both branches and
    start false at the new root. *)

(** 原子在两支上沿用原赋值，在新根处均不成立。 *)

Definition RootValuation {V : Type}
    (v : V → UpperSet P) (w : V → UpperSet Q) (p : V)
  : UpperSet RootedSum.
Proof.
  refine (MakeUpperSet RootedSum
    (λ x, match x with
          | Some (inl a) => v p a
          | Some (inr b) => w p b
          | None => Empty_set
          end) _).
  constructor. intros [[x|x]|] [[y|y]|] e t;
    try solve [destruct e | destruct t].
  - exact (@upper_closed _ (v p) _ x y e t).
  - exact (@upper_closed _ (w p) _ x y e t).
Defined.

End Root.
