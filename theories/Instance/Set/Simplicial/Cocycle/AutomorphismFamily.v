From Cats Require Export Instance.Set.Simplicial.Cocycle.AutomorphismTransport
  Algebra.Group.ConjugationFamily.
From Cats Require Import Cat.Core Cat.CatCat Cat.Groupoid.CoreGpd
  Cat.Functor.Core Cat.Natural.

(** * The Family of Actual Automorphism Categories

    Vary the actual cocycle model through its core, retaining every selected
    inverse. Morphism equality and functor laws retain natural isomorphisms
    between the corresponding conjugation functors. *)

(** * 实际自同构范畴族

    沿核心改变实际 cocycle 模型，保留每个选定逆。态射相等和函子律保留相应
    共轭函子之间的自然同构。 *)

(** ** Fixed Native Coefficients and Independent Model Bounds

    All monoids belong to one fixed native-size family. *)

(** ** 固定原生系数及独立模型界

    所有幺半群属于同一固定原生大小的族。 *)

Section Family.
Universes h e l u p.
Let C := CocycleModelCat@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _}.

(** The general groupoid construction uses exactly the model core's inverses. *)

(** 一般群胚构造恰使用模型核心的逆。 *)

Definition CocycleAutFamilyF : Fct (CoreCat C) CatCat
  := GpdEndMonoidFamilyF (CoreCat C) (CoreCat_IsGpd C).

(** Actual arrows retain the same given forward map and stored reverse. *)

(** 实际态射保留同一给定正向映射和所存反向映射。 *)

Lemma cocycle_aut_family_map {M N : Monoid@{h e l}}
    (i : @Hom (CoreCat C) M N)
    (f : CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M)
  : (@fmap _ _ (@fmap _ _ CocycleAutFamilyF M N i) tt tt f).1 =
      (i.1 ∘Nv f.1) ∘Nv i.2.1.
Proof.
  unfold CocycleAutFamilyF, GpdEndMonoidFamilyF.
  destruct i as [a [b [L R]]]. reflexivity.
Qed.

End Family.
