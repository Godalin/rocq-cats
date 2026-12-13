From Cats Require Export Cat.ObjectEquality.
From Cats Require Export Cat.Bicategory.Core.

Local Open Scope bicat_scope.

(** * Strictness relative to a 1-cell setoid

    [Cell2Eq] compares parallel 2-cells, not their endpoints. Strictness
    therefore specifies a separate equivalence of 1-cells, with coherent
    comparison 2-cells. Every equality loop must act as an identity; the
    comparison cannot be an arbitrary chosen isomorphism.

    This is strictness in the specified setoid presentation, not a claim of
    native equality of 1-cells or a strictification of every bicategory. *)

(** * 相对于一胞广集的严格性

    [Cell2Eq] 比较平行二胞，不比较端点。因此另行指定一胞等价与相干的比较二胞；
    每个相等环路的作用必须等于恒等，不能随意选择同构。这是在指定广集表示下的严
    格性，不是原生一胞相等，也不声称任意双范畴都已严格化。 *)

Minks.Mixin HasCell1Eq (K : Type)
  extends HasHomCat K
  :=
  { hom_hasObEq (X Y : K) :: HasObEq (HomCat X Y)
  ; Cell1Eq X Y := @ObEq _ (hom_hasObEq X Y)
  ; cell1_eq_to_cell2 X Y := @ob_eq_hom _ (hom_hasObEq X Y)
  }.

Notation "f '≈₁' g" := (Cell1Eq _ _ f g)
  (at level 70, no associativity)
  : bicat_scope.

Arguments cell1_eq_to_cell2 {_ _ _ _ _ _ _} _.

(** Strictness makes composition respectful and identifies the coherence
    isomorphisms with the specified comparisons. *)

(** 严格性要求复合保相等，且相干同构与指定比较箭头相等。 *)

Minks.Mixin IsStrictTwoCat (K : Type)
  extends IsBicat K, HasCell1Eq K
  :=
  { comp1_proper X Y Z
    :: Proper (Cell1Eq Y Z ==> Cell1Eq X Y ==> Cell1Eq X Z)
          (@comp1 K _ _ X Y Z)
  ; cell1_eq_to_cell2_hcomp X Y Z (g g' : Y →₁ Z) (f f' : X →₁ Y)
      (p : g ≈₁ g') (q : f ≈₁ f')
      (r : (g ∘₁ f) ≈₁ (g' ∘₁ f'))
    : cell1_eq_to_cell2 r
      ≈₂ cell1_eq_to_cell2 p ⋆ cell1_eq_to_cell2 q
  ; comp1_id_l X Y (f : X →₁ Y) : (𝟙₁ Y ∘₁ f) ≈₁ f
  ; comp1_id_r X Y (f : X →₁ Y) : (f ∘₁ 𝟙₁ X) ≈₁ f
  ; comp1_assoc W X Y Z (h : Y →₁ Z) (g : X →₁ Y) (f : W →₁ X)
    : ((h ∘₁ g) ∘₁ f) ≈₁ (h ∘₁ (g ∘₁ f))
  ; unitor_l_strict X Y (f : X →₁ Y)
    : unitor_l f ≈₂ cell1_eq_to_cell2 (comp1_id_l X Y f)
  ; unitor_r_strict X Y (f : X →₁ Y)
    : unitor_r f ≈₂ cell1_eq_to_cell2 (comp1_id_r X Y f)
  ; associator_strict W X Y Z (h : Y →₁ Z) (g : X →₁ Y) (f : W →₁ X)
    : associator h g f
      ≈₂ cell1_eq_to_cell2 (comp1_assoc W X Y Z h g f)
  }.

(** A strict two-category retains its underlying bicategory. *)

(** 严格二范畴保留底层双范畴。 *)

Minks.Struct StrictTwoCat
  extends Bicat
  with  hasCell1Eq : HasCell1Eq,
        isStrictTwoCat : IsStrictTwoCat.

(** ** Transport in Hom-Categories

    Only the chosen one-cell equality and its action are needed for
    vertical transport. *)

(** ** Hom 范畴中的运输

    垂直运输只要求指定的一胞相等及其作用。 *)

Section CellTransport.
Context {K : Type}
  `{HC : !HasHomCat K} `{E : !@HasCell1Eq K HC}.

(** Each hom-category carries exactly the specified one-cell equality. *)

(** 每个 Hom 范畴的对象相等恰为指定的一胞相等。 *)

Definition StrictHomEqCat (X Y : K)
  : EqCat
  := MakeEqCat (HomCat X Y) (hom_hasObEq X Y).

(** Equality witnesses need not be equal. Only their action is equivalent. *)

(** 相等见证本身不必相等，只要求其作用等价。 *)

Theorem cell1_eq_to_cell2_unique {X Y} {f g : X →₁ Y}
    (p q : f ≈₁ g)
  : cell1_eq_to_cell2 p ≈₂ cell1_eq_to_cell2 q.
Proof. exact (ob_eq_hom_unique p q). Qed.

(** The two-cell induced by designated one-cell equality is invertible. *)

(** 指定一胞相等诱导的二胞可逆。 *)

Definition cell1_eq_to_cell2_iso {X Y} {f g : X →₁ Y}
    (p : f ≈₁ g)
  : is_iso (cell1_eq_to_cell2 p).
Proof. exact (ob_eq_hom_iso p). Defined.

(** ** Transport of 2-cell Endpoints *)

(** ** 二胞端点的运输 *)

(** Change both endpoints of a two-cell using designated one-cell equalities. *)

(** 用指定一胞相等改变二胞的两个端点。 *)

Definition cell2_transport {X Y} {f f' g g' : X →₁ Y}
    (p : f ≈₁ f') (q : g ≈₁ g') (α : f ⇒₂ g)
  : f' ⇒₂ g'
  := hom_transport p q α.

Local Notation "α '⟦' p ',' q '⟧₂'" := (cell2_transport p q α)
  (at level 1, left associativity)
  : bicat_scope.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance cell2_transport_proper {X Y} {f f' g g' : X →₁ Y}
    (p : f ≈₁ f') (q : g ≈₁ g')
  : Proper (Cell2Eq ==> Cell2Eq) (cell2_transport p q).
Proof. exact (hom_transport_proper p q). Qed.

(** Changing equality witnesses leaves the resulting action equal. *)

(** 改变相等见证后，所得作用仍然相等。 *)

Theorem cell2_transport_witness_independent {X Y} {f f' g g' : X →₁ Y}
    (p p' : f ≈₁ f') (q q' : g ≈₁ g') (α : f ⇒₂ g)
  : α⟦p, q⟧₂ ≈₂ α⟦p', q'⟧₂.
Proof. exact (hom_transport_witness_independent p p' q q' α). Qed.

(** Compatibility with identities for [cell2_transport]. *)

(** [cell2_transport] 与恒等的相容性。 *)

Theorem cell2_transport_id {X Y} {f g : X →₁ Y}
    (p : f ≈₁ f) (q : g ≈₁ g) (α : f ⇒₂ g)
  : α⟦p, q⟧₂ ≈₂ α.
Proof. exact (hom_transport_id p q α). Qed.

(** Compatibility with composition for [cell2_transport]. *)

(** [cell2_transport] 与复合的相容性。 *)

Theorem cell2_transport_comp {X Y} {f f' f'' g g' g'' : X →₁ Y}
    (p : f ≈₁ f') (p' : f' ≈₁ f'') (r : f ≈₁ f'')
    (q : g ≈₁ g') (q' : g' ≈₁ g'') (s : g ≈₁ g'')
    (α : f ⇒₂ g)
  : α⟦p, q⟧₂⟦p', q'⟧₂ ≈₂ α⟦r, s⟧₂.
Proof. exact (hom_transport_trans p p' r q q' s α). Qed.

(** Transporting along inverse endpoint equalities recovers the two-cell. *)

(** 沿逆端点相等运输，恢复原二胞。 *)

Theorem cell2_transport_inv {X Y} {f f' g g' : X →₁ Y}
    (p : f ≈₁ f') (q : g ≈₁ g') (α : f ⇒₂ g)
  : α⟦p, q⟧₂⟦symmetry p, symmetry q⟧₂ ≈₂ α.
Proof. exact (hom_transport_inv p q α). Qed.

(** Compatibility with vertical composition for [cell2_transport]. *)

(** [cell2_transport] 与垂直复合的相容性。 *)

Theorem cell2_transport_comp_v {X Y} {f f' g g' h h' : X →₁ Y}
    (p : f ≈₁ f') (q : g ≈₁ g') (r : h ≈₁ h')
    (β : g ⇒₂ h) (α : f ⇒₂ g)
  : (β ∘₂ α)⟦p, r⟧₂ ≈₂ β⟦q, r⟧₂ ∘₂ α⟦p, q⟧₂.
Proof. exact (hom_transport_comp p q r β α). Qed.

End CellTransport.

Notation "α '⟦' p ',' q '⟧₂'" := (cell2_transport p q α)
  (at level 1, left associativity)
  : bicat_scope.

(** ** Horizontal Composition in a Strict Two-Category

    Strictness supplies an ordinary category of one-cells and makes
    horizontal composition commute with transport. *)

(** ** 严格二范畴中的水平复合

    严格性给出一胞构成的普通范畴，并使水平复合与运输交换。 *)

Section StrictComposition.
Context (K : StrictTwoCat).

(** Forget the two-cells, retaining the given equality of one-cells.
    This relation can be finer than isomorphism in the hom-category. *)

(** 忘掉二胞并保留指定的一胞相等。该关系可以比 Hom 范畴的同构更细。 *)

Definition StrictCellCat
  : Cat
  := MakeCat K
    {|CatHomSet X Y := ObSet (StrictHomEqCat X Y)
    ; cat_id X := 𝟙₁ X
    ; cat_comp X Y Z g f := g ∘₁ f
    ; cat_comp_proper := comp1_proper
    ; cat_comp_id_r := comp1_id_r
    ; cat_comp_id_l := comp1_id_l
    ; cat_comp_assoc := comp1_assoc
    |}.

(** Compatibility with horizontal composition for [cell2_transport]. *)

(** [cell2_transport] 与水平复合的相容性。 *)

Theorem cell2_transport_comp_h {X Y Z}
    {f0 f0' f1 f1' : X →₁ Y} {g0 g0' g1 g1' : Y →₁ Z}
    (p0 : f0 ≈₁ f0') (p1 : f1 ≈₁ f1')
    (q0 : g0 ≈₁ g0') (q1 : g1 ≈₁ g1')
    (β : g0 ⇒₂ g1) (α : f0 ⇒₂ f1)
  : (β ⋆ α)⟦comp1_proper X Y Z _ _ q0 _ _ p0,
      comp1_proper X Y Z _ _ q1 _ _ p1⟧₂
    ≈₂ β⟦q0, q1⟧₂ ⋆ α⟦p0, p1⟧₂.
Proof.
  unfold cell2_transport, hom_transport.
  transitivity ((cell1_eq_to_cell2 q1 ⋆ cell1_eq_to_cell2 p1) ∘₂
    (β ⋆ α) ∘₂ (cell1_eq_to_cell2 (symmetry q0) ⋆
      cell1_eq_to_cell2 (symmetry p0))).
  - apply comp2_v_proper.
    + apply cell1_eq_to_cell2_hcomp.
    + apply comp2_v_proper; [reflexivity | apply cell1_eq_to_cell2_hcomp].
  - rewrite <- !comp2_interchange. reflexivity.
Qed.

End StrictComposition.
