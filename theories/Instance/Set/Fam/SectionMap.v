From Cats Require Import
  Cat.Core
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Fixed
  Instance.Set.Fam.Cat
  Instance.Set.Fam.Fibration
  Instance.Set.Fam.Section.

(** * Family Morphisms Acting on Sections *)

(** * 族态射作用于截面 *)

(** A fiberwise map over a fixed base acts on coherent sections. *)

(** 固定基底上的逐纤维映射作用于相干截面。 *)

Program Definition section_fam_map_resp {X : SetC} {A B : FamS X}
    (φ : A →Fam B)
  : SectionS A →r SectionS B
  := MakeFunS_resp
    {|resp_func s := MakeSectionS_resp (λ x, φ x (s x)) {|section_proper := _|}
    |}.
Next Obligation.
  transitivity (φ y (transpS A p (s x))).
  - symmetry. apply (fam_map_naturality φ).
  - apply func_proper. exact (section_proper s p).
Qed.
Next Obligation. intros s t H x. apply func_proper. exact (H x). Qed.

Infix "▷Fam" := section_fam_map_resp
  (at level 40, left associativity)
  : cat_scope.

(** The fiber map sends sections to sections over the reindexed target. *)

(** 纤维映射将截面送到重索引后目标族的截面。 *)

Definition section_map_resp {U V : FamC} (φ : FamF U V)
  : SectionS U →r SectionS V[φ]S
  := section_fam_map_resp (fiber_map φ).

Infix "▷" := section_map_resp
  (at level 40, left associativity)
  : cat_scope.

(** Over a further base map, use the composition comparison to land in
    the family reindexed along the composite. *)

(** 再沿基底映射重索引时，用复合比较将截面送到沿复合映射重索引的族。 *)

Definition section_map_over_resp {X : SetC} {U V : FamC}
    (φ : FamF U V) (f : X →r U)
  : SectionS U[f]S →r SectionS V[φ ∘r f]S
  := section_fam_map_resp (fiber_map_over φ f).

Notation "φ '▷[' f ']' s" := (section_map_over_resp φ f s)
  (at level 40, left associativity, format "φ  ▷[ f ]  s")
  : cat_scope.

(** Equivalent family morphisms may have different base representatives. Their
    images are compared after transport along the retained base witness. *)

(** 等价族态射可能使用不同基底代表，其像沿保留的基底见证运输后比较。 *)

Theorem section_map_equiv {U V : FamC} {φ ψ : FamF U V}
    (Hφψ : FamFEq φ ψ) {s t : SectionS_resp U} (Hst : s ≈s t)
  : ∃ p : φ ≈f ψ,
      ∀ x, transpS V (p x) ((φ ▷ s) x) ≈S (ψ ▷ t) x.
Proof.
  destruct Hφψ as [p Hp]. exists p. intros x.
  transitivity (fiber_map ψ x (s x)).
  - exact (Hp x (s x)).
  - apply func_proper. exact (Hst x).
Qed.

(** Compatibility with identities for [section_map_resp]. *)

(** [section_map_resp] 与恒等的相容性。 *)

Theorem section_map_id {U : FamC} (s : SectionS_resp U) (x : U)
  : (fam_id ▷ s) x ≈S s x.
Proof. reflexivity. Qed.

(** Compatibility with composition for [section_map_resp]. *)

(** [section_map_resp] 与复合的相容性。 *)

Theorem section_map_comp {U V W : FamC} (ψ : FamF V W) (φ : FamF U V)
    (s : SectionS_resp U)
  : (fam_comp ψ φ ▷ s) ≈s (ψ ▷[φ] (φ ▷ s)).
Proof. intros x. reflexivity. Qed.

(** The action over a base map is the ordinary action of the corresponding
    reindexed family morphism, followed by the identity comparison on
    sections. *)

(** 基底映射上的作用等于相应重索引族态射的普通作用，再接截面的恒等比较。 *)

Theorem section_map_reindex_family {X : SetC} {U V : FamC} (φ : FamF U V)
    (f : X →r U) (s : SectionS_resp U[f]S)
  : (φ⟦f⟧ ▷ s) ≈s section_reindex (φ ▷[f] s) (id_resp (X := X)).
Proof. intros x. reflexivity. Qed.

(** Reindexing and mapping agree on values in the same fiber. The two
    reindexed family records are related by the composition comparison. *)

(** 重索引与映射在同一纤维中给出相同值，两个重索引族记录由复合比较关联。 *)

Theorem section_map_reindex {X : SetC} {U V : FamC} (φ : FamF U V)
    (s : SectionS_resp U) (f : X →r U) (x : X)
  : (φ ▷[f] (section_reindex s f)) x ≈S section_reindex (φ ▷ s) f x.
Proof. reflexivity. Qed.

(** Acting on a section commutes with its map into the total space. *)

(** 截面上的作用与其指向全空间的配对映射交换。 *)

Theorem section_map_pair {U V : FamC} (φ : FamF U V) (s : SectionS_resp U)
  : (fam_total_resp φ ∘r section_pair_resp U (id_resp (X := U))
      (section_reindex s (id_resp (X := U))))
    ≈f section_pair_resp V φ (φ ▷ s).
Proof. intros x. reflexivity. Qed.
