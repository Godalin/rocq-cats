From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import Core.
From Cats Require Export Cat.Section.

(** * Coherent Sections of Families

    A section chooses an element in each fiber and preserves base equivalence
    through the family's transport. Section equality compares these elements
    pointwise, without comparing the proofs of respectfulness. *)

(** * 族的相干截面

    截面在每个纤维中选择元素，并通过族运输保留基底相等。截面相等逐点比较元素，
    不比较保相等证明。 *)

(** A dependent choice of elements, before imposing coherence. *)

(** 逐纤维选取元素，尚未要求相干性。 *)

Definition SectionValues {X : SetC} (A : FamS X) := ∀ x : X, A x.

Identity Coercion section_values_fun : SectionValues >-> Funclass.

(** Transport along every base equivalence preserves the chosen values. *)

(** 沿任意基底相等的运输都保持选定值。 *)

Minks.Mixin IsSection {X : SetC} {A : FamS X} (s : SectionValues A)
  :=
  { section_proper {x y : X} (p : x ≈S y)
    : transpS A p (s x) ≈S s y
  }.

(** A coherent section acts directly on indices. *)

(** 相干截面可直接作用于指标。 *)

Minks.Struct SectionS_resp {X : SetC} (A : FamS X)
  over  sectionValues : @SectionValues X A
  with  isSection : IsSection [X, A, sectionValues].

Arguments MakeSectionS_resp {_ _} _ _.
Arguments SectionS_respToSectionValues {_ _} _.
Arguments SectionS_resp_isSection {_ _} _.
Arguments section_proper {_ _ _} _ {_ _} _.

Coercion SectionS_resp_isSection : SectionS_resp >-> IsSection.

(** Coherent sections are equal when their values are fiberwise equal. *)

(** 相干截面相等，当且仅当其值逐纤维相等。 *)

Definition SectionEq {X : SetC} {A : FamS X} (s t : SectionS_resp A)
  := PiEq (D := A) s t.

Infix "≈s" := SectionEq
  (at level 70, no associativity)
  : cat_scope.

(** [SectionEq] is an equivalence relation. *)

(** [SectionEq] 是等价关系。 *)

Global Instance SectionEq_Equivalence {X A}
  : Equivalence (@SectionEq X A).
Proof.
  split.
  - intros s x. reflexivity.
  - intros s t H x. symmetry. exact (H x).
  - intros s t u Hst Htu x. transitivity (t x); [apply Hst | apply Htu].
Qed.

(** The setoid of coherent sections with pointwise equality. *)

(** 以逐点相等比较相干截面的广集。 *)

Program Definition SectionS_HasEquiv {X : SetC} (A : FamS X)
  : HasEquiv (SectionS_resp A)
  :=
  {|set_equiv := SectionEq
  |}.

(** Pack the selected equality as [SectionS]. *)

(** 用选定的相等关系打包广集 [SectionS]。 *)

Canonical SectionS {X : SetC} (A : FamS X)
  : SetC
  := MakeSetC (SectionS_resp A) (SectionS_HasEquiv A).

(** ** Reindexing Sections *)

(** ** 截面的重索引 *)

(** Precompose a coherent section with a respectful base map. *)

(** 将相干截面与保相等基底映射预合成。 *)

Program Definition section_reindex {X Y : SetC} {A : FamS Y}
    (s : SectionS_resp A) (f : X →r Y)
  : SectionS_resp A[f]S
  := MakeSectionS_resp (λ x, s (f x)) {|section_proper := _|}.
Next Obligation. exact (section_proper s (func_proper f x y p)). Qed.

(** Section reindexing as a respectful map between section setoids. *)

(** 截面重索引作为截面广集间的保相等映射。 *)

Program Definition section_reindex_resp {X Y : SetC} (A : FamS Y) (f : X →r Y)
  : SectionS A →r SectionS A[f]S
  := MakeFunS_resp {|resp_func s := section_reindex s f|}.
Next Obligation.
  intros s t H x. exact (H (f x)).
Qed.

(** These laws compare values in the same fiber. They do not assert equality
    of the differently indexed family records or their coherence proofs. *)

(** 这些定律在同一纤维内比较值，不声称不同索引的族记录或相干性证明原生相等。 *)

Theorem section_reindex_id {X : SetC} {A : FamS X}
    (s : SectionS_resp A) (x : X)
  : section_reindex s (id_resp (X := X)) x ≈S s x.
Proof. reflexivity. Qed.

(** Compatibility with composition for [section_reindex]. *)

(** [section_reindex] 与复合的相容性。 *)

Theorem section_reindex_comp {X Y Z : SetC} {A : FamS Z}
    (s : SectionS_resp A) (f : Y →r Z) (g : X →r Y) (x : X)
  : section_reindex (section_reindex s f) g x ≈S section_reindex s (f ∘r g) x.
Proof. reflexivity. Qed.

(** ** Generic Element and Pairing

    Over the total space, the second coordinate is a section of the family
    reindexed along its projection. A base map and a section of its reindexed
    family determine a unique map into the total space. *)

(** ** 泛元素与配对

    在全空间上，第二坐标是沿投影重索引族的截面。基底映射与其重索引族的截面唯一
    确定指向全空间的映射。 *)

(** Read a total map's fiber components as a coherent section. Witness
    independence compares its stored base equality with the projected one. *)

(** 将全空间映射的纤维分量读作相干截面。见证独立性把映射保存的基底相等
    与投影所得的相等作比较。 *)

Program Definition section_of_total {X Y : SetC} (A : FamS Y)
    (h : X →r SigS Y A)
  : SectionS_resp A[sig_base_resp A ∘r h]S
  := MakeSectionS_resp (λ x, (h x).2) {|section_proper := _|}.
Next Obligation.
  pose (Hh := func_proper h x y p).
  transitivity (transpS A Hh.1 (h x).2).
  - apply transpS_witness_independent.
  - exact Hh.2.
Qed.

(** The second projection is the generic section over the total space. *)

(** 第二投影是全空间上的泛截面。 *)

Program Definition section_var {X : SetC} (A : FamS X)
  : SectionS_resp A[sig_base_resp A]S
  := MakeSectionS_resp (λ a, a.2) {|section_proper := _|}.
Next Obligation. destruct p as [q Hq]. exact Hq. Qed.

(** ** Pairing over a Fixed Base Map

    For [f : X →r Y], sections of the reindexed family give maps into
    the total space over [f]. *)

(** ** 固定基底映射上的配对

    给定 [f : X →r Y]，重索引族的截面给出位于 [f] 上的全空间映射。 *)

Section SectionPairing.

Context {X Y : SetC} (A : FamS Y) (f : X →r Y).

(** A base map and a reindexed section determine a unique map into the total
    space. *)

(** 基底映射与重索引截面唯一确定指向全空间的映射。 *)

Definition section_pair_universal (s : SectionS_resp A[f]S)
  : ∃ h : X →r SigS Y A,
      is_unique (λ h : X →r SigS Y A, ∃ p : sig_base_resp A ∘r h ≈f f,
        ∀ x, transpS A (p x) (h x).2 ≈S s x) h.
Proof.
  unshelve notypeclasses refine
    (MakeFunS_resp {|resp_func x := (f x; s x); resp_proper := _|}; _).
  - intros x y p. exists (func_proper f x y p). exact (section_proper s p).
  - split.
    + exists (λ x, reflS (x := f x)). intros x. apply transpS_id.
    + intros h [p Hp] x. exists (p x). exact (Hp x).
Defined.

(** The respectful total-space map obtained by pairing a base map and a
    section. *)

(** 配对基底映射与截面得到的保相等全空间映射。 *)

Definition section_pair_resp (s : SectionS_resp A[f]S)
  : X →r SigS Y A
  := (section_pair_universal s).1.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance section_pair_proper
  : Proper (SectionEq ==> FunEq) section_pair_resp.
Proof.
  intros s t H x. exists (reflS (x := f x)).
  transitivity (s x); [apply transpS_id | exact (H x)].
Qed.

(** The first projection of section pairing recovers its base map. *)

(** 截面配对的第一投影恢复基底映射。 *)

Theorem section_pair_β1 (s : SectionS_resp A[f]S)
  : sig_base_resp A ∘r section_pair_resp s ≈f f.
Proof. intros x. reflexivity. Qed.

(** After aligning the base projection, section pairing recovers its section
    value. *)

(** 对齐基底投影后，截面配对恢复截面的值。 *)

Theorem section_pair_β2 (s : SectionS_resp A[f]S) (x : X)
  : section_var A (section_pair_resp s x) ≈S s x.
Proof. reflexivity. Qed.

End SectionPairing.

(** A total-space map is recovered from its base projection and fiber section. *)

(** 全空间映射由基底投影与纤维截面恢复。 *)

Theorem section_pair_η {X Y : SetC} (A : FamS Y) (h : X →r SigS Y A)
  : h ≈f section_pair_resp A (sig_base_resp A ∘r h) (section_of_total A h).
Proof.
  intros x. change (h x ≈ΣS ((h x).1; (h x).2)).
  destruct (h x) as [y a]. reflexivity.
Qed.

(** ** Sections of Projections

    A categorical section retains a right-inverse witness. Its equality
    compares the underlying maps, independently of the chosen witnesses. *)

(** ** 投影的截面

    范畴截面保留右逆见证，其相等只比较底层映射，与所选见证无关。 *)

Section ProjectionSections.

Context {X : SetC} (A : FamS X).

Program Definition section_to_projection_resp
  : SectionS A →r SectionOfS (C := SetCat) (sig_base_resp A)
  := MakeFunS_resp
    {|resp_func s :=
        (section_pair_resp A (id_resp (X := X)) (section_reindex s id_resp);
         section_pair_β1 A id_resp (section_reindex s id_resp))
    |}.
Next Obligation.
  intros s t H x. exists (reflS (x := x)).
  transitivity (s x); [apply transpS_id | exact (H x)].
Qed.

(** The image of a categorical section may lie over a representative only
    equivalent to its argument. Its right-inverse witness supplies the
    transport. *)

(** 范畴截面的像可能仅落在与参数等价的基底代表上，其右逆见证提供所需运输。 *)

Program Definition section_from_projection
    (s : SectionOfS (C := SetCat) (sig_base_resp A))
  : SectionS_resp A
  := MakeSectionS_resp (λ x, transpS A (s.2 x) (s.1 x).2)
    {|section_proper := _|}.
Next Obligation.
  destruct (func_proper s.1 x y p) as [q Hq].
  assert (r : (s.1 x).1 ≈S y).
  { transitivity x; [exact (s.2 x) | exact p]. }
  transitivity (transpS A r (s.1 x).2).
  - symmetry. apply transpS_comp.
  - transitivity (transpS A (s.2 y) (transpS A q (s.1 x).2)).
    + apply transpS_comp.
    + apply func_proper. exact Hq.
Qed.

(** Recover a coherent fiber section from a categorical section of the total
    projection. *)

(** 从全空间投影的范畴截面恢复相干纤维截面。 *)

Program Definition section_from_projection_resp
  : SectionOfS (C := SetCat) (sig_base_resp A) →r SectionS A
  := MakeFunS_resp {|resp_func := section_from_projection|}.
Next Obligation.
  intros s t H x. destruct (H x) as [p Hp].
  change (transpS A (s.2 x) (s.1 x).2 ≈S transpS A (t.2 x) (t.1 x).2).
  transitivity (transpS A (t.2 x) (transpS A p (s.1 x).2)).
  - apply transpS_comp.
  - apply func_proper. exact Hp.
Qed.

(** Coherent sections are isomorphic to categorical sections of the total
    projection. *)

(** 相干截面同构于全空间投影的范畴截面。 *)

Definition section_projection_iso
  : SectionS A ≅[SetCat] SectionOfS (C := SetCat) (sig_base_resp A).
Proof.
  exists section_to_projection_resp, section_from_projection_resp. split.
  - intros s x. apply transpS_id.
  - intros s x.
    change ((x; transpS A (s.2 x) (s.1 x).2) ≈ΣS s.1 x).
    assert (p : x ≈S (s.1 x).1) by (symmetry; exact (s.2 x)).
    exists p. apply transpS_inv.
Defined.

End ProjectionSections.
