From Cats Require Export
  Instance.Set.Simplicial.Cocycle.AutomorphismAction
  Algebra.Group.Conjugation.
From Cats Require Import Cat.Groupoid.CoreGpd Cat.CatCat Cat.Functor.Core Cat.Natural
  Instance.Set.Simplicial.Cocycle.CoefficientInverses.

Local Open Scope algebra_scope.

(** * Transport of Actual Cocycle Automorphisms

    A supplied actual homotopy equivalence supplies an isomorphism in the
    model core. The accepted endomorphism conjugation functor then transports
    automorphisms, retaining the original forward map and chosen reverse. *)

(** * 实际 Cocycle 自同构的运输

    给定实际同伦等价提供模型核心中的同构。已接收的自态射共轭函子随后运输
    自同构，保留原正向映射及选定反向映射。 *)

(** ** A Specified Actual Equivalence

    Fix native coefficient sizes, independent model bounds and two monoids
    in the same model family. No group structure on coefficients is assumed. *)

(** ** 指定实际等价

    固定原生系数大小、独立模型上界及同一模型族中的两个幺半群，不要求系数具有群结构。 *)

Section Transport.
Universes h e l u p.
Let C := CocycleModelCat@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _}.
Let G (M : Monoid@{h e l}) := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Context {M N : Monoid@{h e l}}
    (a : @Hom C M N) (H : is_cocycle_homotopy_equiv a).

(** The core's inverse reads the same stored inverse of the supplied map. *)

(** 核心的逆读取给定映射中同一个所存逆。 *)

Definition CocycleTransportCoreIso : M ≅[CoreCat C] N.
Proof.
  pose (j := CocycleCoreOfHomotopy a H).
  exact (j; @gpd_iso (CoreCat C) (CoreCat_IsGpd C) M N j).
Defined.

(** Reuse the same weak-layer operation on the model core. *)

(** 在模型核心上复用同一个弱层操作。 *)

Definition CocycleAutTransportF : Fct B(G M) B(G N)
  := EndMonoidConjugationF CocycleTransportCoreIso.

(** The actual native map uses the supplied forward and reverse in order. *)

(** 实际原生映射按顺序使用给定正向与反向映射。 *)

Lemma cocycle_aut_transport_map (f : G M)
  : (@fmap _ _ CocycleAutTransportF tt tt f).1 = (a ∘Nv f.1) ∘Nv H.1.
Proof.
  unfold CocycleAutTransportF, CocycleTransportCoreIso.
  destruct H as [b [L R]]. reflexivity.
Qed.

(** The same generic reverse functor and comparisons give the category isomorphism. *)

(** 同一一般反向函子及比较给出范畴同构。 *)

Definition cocycle_aut_transport_equivalence : B(G M) ≅[CatCat] B(G N).
Proof.
  exists CocycleAutTransportF, (EndMonoidConjugationF (iso_symm CocycleTransportCoreIso)).
  split.
  - exact (end_monoid_conjugation_unit_iso CocycleTransportCoreIso).
  - exact (end_monoid_conjugation_counit_iso CocycleTransportCoreIso).
Defined.

(** Preservation of the selected loop inverses is inherited from the prerequisite. *)

(** 保持选定圈逆的性质继承自前置。 *)

Lemma cocycle_aut_transport_inv (f : G M)
  : @fmap _ _ CocycleAutTransportF tt tt (@inv _ _ _ (hasInverse (G M)) f) ≈S
      @inv _ _ _ (hasInverse (G N)) (@fmap _ _ CocycleAutTransportF tt tt f).
Proof.
  exact (end_group_conjugation_inv CocycleTransportCoreIso
    (@EndHasInverse (CoreCat C) (CoreCat_IsGpd C) M)
    (@EndHasInverse (CoreCat C) (CoreCat_IsGpd C) N) f).
Qed.

(** On original coefficients, transport is forward action after the loop
    action after the supplied reverse action. *)

(** 在原系数上，运输依次施加给定反向作用、圈作用和正向作用。 *)

Lemma cocycle_aut_transport_action (f : G M) (x : N)
  : @fmap _ _ (CocycleAutActionF N) tt tt (@fmap _ _ CocycleAutTransportF tt tt f) x ≈S
      @fmap _ _ (CocycleRecoveredF a) tt tt
        (@fmap _ _ (CocycleAutActionF M) tt tt f
          (@fmap _ _ (CocycleRecoveredF H.1) tt tt x)).
Proof.
  change (@fmap _ _ (CocycleRecoveredF (@fmap _ _ CocycleAutTransportF tt tt f).1) tt tt x ≈S
    @fmap _ _ (CocycleRecoveredF a) tt tt
      (@fmap _ _ (CocycleRecoveredF f.1) tt tt
        (@fmap _ _ (CocycleRecoveredF H.1) tt tt x))).
  rewrite cocycle_aut_transport_map.
  transitivity (@fmap _ _ (CocycleRecoveredF (a ∘Nv f.1)) tt tt
    (@fmap _ _ (CocycleRecoveredF H.1) tt tt x)).
  - apply cocycle_recovered_comp.
  - exact (cocycle_recovered_comp f.1 a (@fmap _ _ (CocycleRecoveredF H.1) tt tt x)).
Qed.

End Transport.

(** ** Comparing Independent Equivalence Witnesses

    Fix the same actual forward map and two independently supplied inverse
    witnesses. The general forward-arrow comparison supplies coherence. *)

(** ** 比较独立等价见证

    固定同一实际正向映射及两份独立给定的逆见证，由一般正向箭头比较给出相干性。 *)

Section ChoiceComparison.
Universes h e l u p.
Context {M N : Monoid@{h e l}}
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (H K : is_cocycle_homotopy_equiv a).
Let G := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.

(** The chosen data remain independent; only their transported arrows are compared. *)

(** 选定数据保持独立，仅比较其运输后的箭头。 *)

Lemma cocycle_aut_transport_choice (f : G)
  : @fmap _ _ (CocycleAutTransportF a H) tt tt f ≈S
      @fmap _ _ (CocycleAutTransportF a K) tt tt f.
Proof.
  apply (end_monoid_conjugation_equiv
    (CocycleTransportCoreIso a H) (CocycleTransportCoreIso a K)).
  change (a ≈N a). reflexivity.
Qed.

End ChoiceComparison.
