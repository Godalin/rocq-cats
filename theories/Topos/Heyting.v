From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Equalizer
  Cat.Pullback
  Cat.Limit.Finite
  Order.Heyting
  Topos.Core
  Topos.Sub
  Topos.Conjunction
  Topos.PredicateOrder
  Topos.Implication
  Topos.Bottom
  Topos.Disjunction.

(** * The Heyting Algebra of Classifier Predicates

    Order the arrows into the classifier by their existing entailment
    factors. Mutual entailment recovers the given equality of arrows. *)

(** * 分类子谓词的海廷代数

    按已有的蕴含分解因子给指向分类子的箭头排序。
    相互蕴含恰好恢复给定的箭头相等。 *)

Section ClassifierPredicates.
Context {C : Cat} `{HT : !HasTerminal C}
    `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C} (X : C).

Program Definition ClassifierPoset : Poset
  := MakePoset (HomSet X Ω)
       {|leq (f g : HomSet X Ω) := f ⊢Ω g|}
       {|leq_of_equiv := _
       ; leq_trans := _
       |}
       {|leq_antisym := _|}.
Next Obligation.
  refine (fst (snd (predicate_le_eq x y) _)). assumption.
Defined.
Next Obligation.
  apply (predicate_le_trans (g := y)); assumption.
Defined.
Next Obligation.
  apply (fst (predicate_le_eq x y)). split; assumption.
Qed.

Definition ClassifierPoset_HasTop : HasTop ClassifierPoset
  :=
  {|top := (truth ∘ ! : ClassifierPoset)
  ; leq_top := predicate_le_top
  |}.

(** Products suffice for conjunction. Its right adjoint also uses
    the chosen equalizers. *)

(** 合取只需积，其右伴随还用到选定的等化子。 *)

Context `{HP : !HasProduct C}.

Definition ClassifierPoset_HasMeet : HasMeet ClassifierPoset
  :=
  {|meet (f g : ClassifierPoset) := f ∧Ω g
  ; meet_universal f g :=
      ((predicate_conjunction_left f g, predicate_conjunction_right f g),
       λ r, predicate_conjunction_pair)
  |}.

Context `{HE : !HasEqualizer C}.

Definition ClassifierPoset_HasImplication
  : @HasImplication ClassifierPoset _ ClassifierPoset_HasMeet
  := @Build_HasImplication ClassifierPoset _ ClassifierPoset_HasMeet
       implication (λ f g r, predicate_implication_universal r f g).

(** Quantification over truth values supplies bottom and disjunction. *)

(** 对真值的量化给出底元和析取。 *)

Context `{HX : !HasExponential HP}.

Definition ClassifierPoset_HasBottom : HasBottom ClassifierPoset
  := BottomOfLeast (S := ClassifierPoset) ⊥Ω predicate_bottom.

Definition ClassifierPoset_HasJoin : HasJoin ClassifierPoset
  := JoinOfUniversal (S := ClassifierPoset) disjunction
       (λ f g,
         ((predicate_disjunction_left f g, predicate_disjunction_right f g),
          λ r h k, snd (predicate_disjunction_universal f g r) (h,k))).

Definition ClassifierLattice : Lattice
  := LatticeOfHasLattice ClassifierPoset
       (MakeHasLattice ClassifierPoset
         ClassifierPoset_HasMeet ClassifierPoset_HasJoin).

Definition ClassifierHeyting : HeytingAlgebra
  := HeytingAlgebraOfBoundedLattice
       (BoundedLatticeOfLatticeWithTop
         (LatticeWithTopOfLattice ClassifierLattice ClassifierPoset_HasTop)
         ClassifierPoset_HasBottom)
       ClassifierPoset_HasImplication.

End ClassifierPredicates.

(** A topos already has the products and pullbacks needed to choose
    the equalizers used in this construction. *)

(** 拓扑斯已有的积和拉回足以选取此构造所需的等化子。 *)

Definition ToposHeyting {T : Topos} (X : T) : HeytingAlgebra
  := @ClassifierHeyting T _ _ _ X _ ProductPullbackEqualizer _.
