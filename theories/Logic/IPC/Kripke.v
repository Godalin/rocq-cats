From Cats.Logic Require Export Consequence.
From Cats.Logic.Kripke Require Export Modality.
From Cats.Logic.IPC Require Export Topology.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.
#[local]
Open Scope kripke_scope.

(** * Kripke Semantics

    Worlds form a preorder. An atom holds on an upper set,
    equivalently an open of the Alexandrov topology. Implication
    tests every accessible world, including the current one. *)

(** * 克里普克语义

    世界构成预序。原子命题的成立范围是上集，也就是亚历山德罗夫
    拓扑的开集。蕴含要检验每个可达世界，包括当前世界。 *)

Section Kripke.
Context {P : Preorder} {V : Type} (v : V → UpperSet P).
Let K := UpperModel v.

Fixpoint kripke (A : Formula V) (x : P)
  : Type
  := match A with
     | atom p => @holds V K _ p x
     | ⊤ᵢ => unit
     | ⊥ᵢ => Empty_set
     | B ∧ᵢ C => kripke B x ∧ kripke C x
     | B ∨ᵢ C => kripke B x ∨ kripke C x
     | B ⇒ᵢ C => (□[K] (λ y, kripke B y → kripke C y)) x
     end.

(** Persistence uses upward closure at atoms and transitivity
    of accessibility at implication. *)

(** 持久性在原子处使用上闭性，在蕴含处使用可达关系的传递性。 *)

Definition kripke_persistent (A : Formula V)
  : is_upper (@leq P _) (kripke A).
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j].
  - intros x y h a. exact (@upper_closed _ (v p) _ x y h a).
  - exact (λ _ _ _ p, p).
  - exact (λ _ _ _ p, p).
  - exact (upper_inter _ i j).
  - intros x y e [p|q].
    + left. exact (i x y e p).
    + right. exact (j x y e q).
  - intros x y e h z a. exact (h z (transitivity e a)).
Defined.

#[global]
Instance kripke_proper (A : Formula V)
  : Proper ([≈S] ==> iffT) (kripke A).
Proof.
  intros x y e. split; apply kripke_persistent;
    apply leq_of_equiv; [exact e|symmetry; exact e].
Defined.

(** A fixed valuation gives a family of models indexed by
    worlds, with the original equality and finite covers. *)

(** 固定赋值后，各世界构成一个模型族，沿用世界的相等和
    已有的有限覆盖。 *)

Definition WorldSemantics
  : Semantics (Formula V)
  := MakeSemantics (Formula V) P
    {|models := kripke; models_proper := kripke_proper|}.

End Kripke.

(** ** Alexandrov Interpretation

    Interpret the same valuation by opens. The type ascription
    lets membership in the open live high enough to index all
    worlds, even when atomic propositions are small. *)

(** ** Alexandrov 解释

    将同一赋值看成一族开集。类型标注让开集的隶属宇宙足以
    容纳所有世界，即使原子命题的隶属宇宙很小。 *)

Section Alexandrov.
Context {P : Preorder} {V : Type} (v : V → UpperSet P).

Definition AlexValuation (p : V)
  : OpenSet (AlexSpace P).
Proof.
  refine (MakeOpenSet _ (λ x, (v p x : Type)) _). constructor.
  intros x y a t. exact (upper_closed x y a t).
Defined.

Universe m.
Let w : V → OpenSet (AlexSpace@{_ _ _ m _} P) := AlexValuation.

#[local]
Existing Instance AlexSpace_HasBasis.

(** The principal upper set is the least neighborhood of [x].
    This is the only topological step in the comparison. *)

(** 主上集是 [x] 的最小邻域。这是两种语义比较中唯一需要的
    拓扑性质。 *)

Definition forces_kripke (A : Formula V)
  : ∀ x : P, forces w x A ↔ kripke v A x.
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j]; intro x.
  - split; exact (λ p, p).
  - split; exact (λ p, p).
  - split; [apply forces_false|intros []].
  - split.
    + intro h. destruct (fst (forces_and w x A B) h) as [a b].
      exact (fst (i x) a, fst (j x) b).
    + intros [a b]. apply (snd (forces_and w x A B)).
      exact (snd (i x) a, snd (j x) b).
  - split.
    + intro h. destruct (fst (forces_or w x A B) h) as [a|b].
      * left. exact (fst (i x) a).
      * right. exact (fst (j x) b).
    + intro h. apply (snd (forces_or w x A B)). destruct h as [a|b].
      * left. exact (snd (i x) a).
      * right. exact (snd (j x) b).
  - split.
    + intros h y e a.
      pose proof (fst (forces_imp w x A B) h) as n.
      exact (fst (j y) (fst (alex_neighborhood x _) n
        y e (snd (i y) a))).
    + intro h. apply (snd (forces_imp w x A B)).
      apply (snd (alex_neighborhood x _)). intros y e a.
      exact (snd (j y) (h y e (fst (i y) a))).
Defined.

(** Transfer a derivation at a world where its assumptions hold. *)

(** 在满足假设的世界，把推导转为结论的强迫见证。 *)

Definition kripke_deriv {Γ A} (d : Γ ⊢ᵢ A) (x : P)
    (h : ∀ B, Hyp Γ B → kripke v B x)
  : kripke v A x
  := fst (forces_kripke A x)
    (forces_deriv w d x (λ B i, snd (forces_kripke B x) (h B i))).

Definition kripke_sound {A} (d : ⊢ᵢ A) (x : P)
  : kripke v A x
  := fst (forces_kripke A x) (forces_sound w d x).

End Alexandrov.
