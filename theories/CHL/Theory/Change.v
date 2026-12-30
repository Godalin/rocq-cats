From Cats Require Export
  Cat.Induced
  Cat.CatCat.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism
  Cat.Functor.Core
  Cat.Natural.

(** * Changing Presentations in an Induced Category

    Two families in one category may index the same objects
    up to isomorphism. Each comparison transports arrows by
    conjugation. The index maps need no inverse equations. *)

(** * 更换诱导范畴中的呈现

    同一范畴中的两族对象可按不同方式索引同构的对象。
    比较同构以共轭搬运箭头，索引映射无需满足互逆方程。 *)

Section Presentations.
Context {C : Cat} {A B : Type} (J : A → C) (K : B → C)
    (r : A → B) (i : ∀ x, J x ≅ K (r x)).

#[program]
Definition InducedChangeF
  : Fct (InducedCat A J) (InducedCat B K)
  := MakeFct
    {|fobj := r
    ; fmap x y f := (i y).1 ∘ f ∘ (i x).2.1
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g h. rewrite h. reflexivity. Qed.
Next Obligation. rewrite comp_id_r. exact (snd (i X).2.2). Qed.
Next Obligation.
  rewrite !comp_assoc, <- (comp_assoc (i Y).2.1),
    (fst (i Y).2.2), comp_id_l. reflexivity.
Qed.

End Presentations.

(** Composing the comparison components gives the unit.
    Swapping the two presentations gives the counit. *)

(** 复合比较分量给出单位，交换两种呈现即得余单位。 *)

Section Comparison.
Context {C : Cat} {A B : Type} (J : A → C) (K : B → C)
    (r : A → B) (s : B → A)
    (i : ∀ x, J x ≅ K (r x)) (j : ∀ y, K y ≅ J (s y)).

Definition induced_change_unit
  : InducedChangeF K J s j ∘F InducedChangeF J K r i ≅N IdF.
Proof.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ x, (iso_trans (i x) (j (r x))).2.1).
  - intros x y f.
    change ((i y).2.1 ∘ (j (r y)).2.1
      ∘ ((j (r y)).1 ∘ ((i y).1 ∘ f ∘ (i x).2.1)
        ∘ (j (r x)).2.1)
      ≈ f ∘ ((i x).2.1 ∘ (j (r x)).2.1)).
    rewrite !comp_assoc, <- (comp_assoc (j (r y)).2.1),
      (fst (j (r y)).2.2), comp_id_l,
      <- (comp_assoc (i y).2.1), (fst (i y).2.2), comp_id_l.
    reflexivity.
  - intro x. exact (iso_symm (iso_trans (i x) (j (r x)))).2.
Defined.

End Comparison.

Definition InducedChangeIso {C : Cat} {A B : Type}
    (J : A → C) (K : B → C) (r : A → B) (s : B → A)
    (i : ∀ x, J x ≅ K (r x)) (j : ∀ y, K y ≅ J (s y))
  : InducedCat A J ≅[CatCat] InducedCat B K.
Proof.
  exists (InducedChangeF J K r i), (InducedChangeF K J s j).
  split; apply induced_change_unit.
Defined.
