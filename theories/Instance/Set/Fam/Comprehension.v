From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Pullback
  Cat.Fibration
  Cat.Comprehension.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat
  Instance.Set.Fam.Reindex
  Instance.Set.Fam.Fibration
  Instance.Set.Fam.Section.

(** * Comprehension of Coherent Families

    Every cartesian family morphism gives a pullback of total spaces. It
    factors through the canonical reindexing by an isomorphism over the
    identity. *)

(** * 相干族的理解结构

    每个笛卡尔族态射给出全空间的拉回；它通过恒等基底上的同构分解为标准重索引。 *)

Definition fam_comprehension_universal
  : is_comprehension FamProjectionN.
Proof.
  intros U V φ Hφ.
  pose (f := famF_base φ).
  assert (H : fmap FamBaseF (fam_reindex V f) ∘ id ≈ fmap FamBaseF φ).
  { intros x. reflexivity. }
  pose (k := cartesian_factor (fam_reindex_cartesian V f) φ id H).
  assert (Hk_iso : @is_iso FamCat _ _ k).
  { apply (cartesian_factor_is_iso Hφ (fam_reindex_cartesian V f) id).
    exists id. split; apply comp_id_l. }
  assert (Hk_base : fmap FamBaseF k ≈ id).
  { exact (cartesian_factor_base (fam_reindex_cartesian V f) φ id H). }
  assert (Hk_comp : FamFEq (fam_comp (fam_reindex V f) k) φ).
  { exact (cartesian_factor_comp (fam_reindex_cartesian V f) φ id H). }
  eapply (pullback_iso (C := SetCat) (p1 := sig_base_resp V[f]S)
    (p2 := fam_total_resp (fam_reindex V f))
    (fmap FamTotalF k) (fct_is_iso FamTotalF k Hk_iso)).
  - transitivity (fmap FamBaseF k ∘ FamProjectionN U).
    + exact (nat_naturality FamProjectionN k).
    + rewrite Hk_base, comp_id_l. reflexivity.
  - change (fmap FamTotalF (fam_reindex V f) ∘ fmap FamTotalF k ≈ fmap FamTotalF φ).
    rewrite <- fmap_comp, Hk_comp. reflexivity.
  - apply fam_reindex_pullback.
Defined.

(** The base and total-space functors of families form a comprehension
    structure. *)

(** 族的基底函子与全空间函子组成理解结构。 *)

Definition FamComprehension
  : Comprehension FamBaseF
  :=
  {|comprehension_lifts := FamBaseF_HasCartLift
  ; hasDisplayProjection :=
    {|ExtF := FamTotalF
    ; projectionN := FamProjectionN
    ; comprehension_universal := fam_comprehension_universal
    |}
  |}.

(** Terms of the family are exactly sections of its display projection, with
    equality comparing the maps rather than their right-inverse proofs. *)

(** 族的项恰好是其显示投影的截面；相等比较映射，不比较右逆证明。 *)

Definition fam_comprehension_section_iso (U : FamC)
  : SectionS U ≅[SetCat] Sec(π[FamComprehension] U)
  := section_projection_iso U.
