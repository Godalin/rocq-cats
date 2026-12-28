From Cats.Topology Require Export Category.
From Cats.Set Require Import Subset Generated.

(** * Initial and Final Topologies

    Generate opens from the inverse images of a family of maps.
    The induction principle is the continuity test for maps into
    the resulting space. The empty union supplies the empty open. *)

(** * 初始拓扑与终拓扑

    从一族映射的开集原像生成拓扑。其归纳原理给出映入所得空间的
    连续性判据。空并给出空开集。 *)

Section InitialFamily.
Universes m.
Context {I : Type} (Y : I → TopSpace@{_ _ m _})
  {S : SetC} (p : ∀ i, S →r Y i).

Inductive InitialOpen : (S → Type@{m}) → Type :=
  | initial_basic (i : I) (V : Y i → Type@{m})
      : is_open (Y i) V → InitialOpen (λ x, V (p i x))
  | initial_ext (U V : S → Type@{m})
      : (∀ x, U x ↔ V x) → InitialOpen U → InitialOpen V
  | initial_full : InitialOpen (λ _, unit)
  | initial_inter (U V : S → Type@{m})
      : InitialOpen U → InitialOpen V → InitialOpen (λ x, U x ∧ V x)
  | initial_union {J : Type@{m}} (U : J → S → Type@{m})
      : (∀ j, InitialOpen (U j)) → InitialOpen (λ x, ∃ j, U j x).

#[program]
Definition InitialTopology
  : HasTopology@{_ _ m _} S
  :=
  {|is_open := InitialOpen
  ; open_ext := initial_ext
  ; open_transport := _
  ; open_full := initial_full
  ; open_inter := initial_inter
  ; open_union := @initial_union
  |}.
Next Obligation.
  revert x y X0 X1.
  induction X as [i V k|U V E _ h| |U V _ a _ b|J U _ a];
    intros x y e w.
  - exact (open_transport k (func_proper (p i) x y e) w).
  - exact (fst (E y) (h x y e (snd (E x) w))).
  - exact tt.
  - exact (a x y e (fst w), b x y e (snd w)).
  - destruct w as [j v]. exists j. exact (a j x y e v).
Qed.

Definition InitialSpace
  : TopSpace
  := MakeTopSpace S InitialTopology.

Definition initial_leg (i : I)
  : ContMap InitialSpace (Y i).
Proof.
  refine (MakeContMap (p i) _). constructor. apply initial_basic.
Defined.

Lemma initial_continuous {Z : TopSpace} (f : Z →r S)
  : IsContinuous Z InitialSpace f
    ↔ ∀ i, IsContinuous Z (Y i) (p i ∘r f).
Proof.
  split.
  - intros h i. constructor. intros V k.
    exact (@open_preimage Z InitialSpace f h (λ x, V (p i x))
      (initial_basic i V k)).
  - intro h. constructor. intros U k.
    induction k as [i V a|U V E _ a| |U V _ a _ b|J U _ a].
    + exact (@open_preimage Z (Y i) _ (h i) V a).
    + exact (open_ext (λ z, E (f z)) a).
    + apply open_full.
    + exact (open_inter a b).
    + exact (open_union (λ j z, U j (f z)) a).
Qed.

End InitialFamily.

(** The final topology tests all incoming maps. Respect for the
    target equality is required even away from their images. *)

(** 终拓扑沿每个给定映射检验原像。在所有像之外，开集也必须
    尊重目标上的指定相等。 *)

Section FinalFamily.
Universes m.
Context {I : Type} (X : I → TopSpace@{_ _ m _})
  {S : SetC} (q : ∀ i, X i →r S).

#[program]
Definition FinalTopology
  : HasTopology@{_ _ m _} S
  :=
  {|is_open U := (∀ x y, x ≈S y → U x → U y)
      ∧ (∀ i, is_open (X i) (λ x, U (q i x)))
  ; open_ext := _
  ; open_transport _ h := fst h
  ; open_full := (λ _ _ _ _, tt, λ _, open_full)
  ; open_inter := _
  ; open_union := _
  |}.
Next Obligation.
  destruct X1 as [t h]. split.
  - intros x y e w. exact (fst (X0 y) (t x y e (snd (X0 x) w))).
  - intro i. exact (open_ext (λ x, X0 (q i x)) (h i)).
Qed.
Next Obligation.
  destruct X0 as [t h], X1 as [s k]. split.
  - intros x y e w. exact (t x y e (fst w), s x y e (snd w)).
  - intro i. exact (open_inter (h i) (k i)).
Qed.
Next Obligation.
  split.
  - intros x y e [j w]. exists j. exact (fst (X0 j) x y e w).
  - intro i. exact (open_union (λ j x, U j (q i x))
      (λ j, snd (X0 j) i)).
Qed.

Definition FinalSpace
  : TopSpace
  := MakeTopSpace S FinalTopology.

Definition final_leg (i : I)
  : ContMap (X i) FinalSpace.
Proof.
  refine (MakeContMap (q i) _). constructor. exact (λ _ h, snd h i).
Defined.

Lemma final_continuous {Z : TopSpace} (f : S →r Z)
  : IsContinuous FinalSpace Z f
    ↔ ∀ i, IsContinuous (X i) Z (f ∘r q i).
Proof.
  split.
  - intros h i. constructor. intros V k.
    exact (snd (@open_preimage FinalSpace Z f h V k) i).
  - intro h. constructor. intros V k. split.
    + intros x y e. exact (open_transport k (func_proper f x y e)).
    + intro i. exact (@open_preimage (X i) Z _ (h i) V k).
Qed.

End FinalFamily.

(** ** Subspaces

    Use the singleton family consisting of the inclusion. The
    chosen membership witnesses do not affect uniqueness. *)

(** ** 子空间

    以包含映射为唯一的生成映射。
    所选隶属见证不影响提升的唯一性。 *)

Section Subspaces.
Context {X : TopSpace} (U : X → Type).
Let j : SubsetS X U →r X := subset_inclusion_resp.

Definition Subspace
  : TopSpace
  := InitialSpace (λ _ : unit, X) (λ _, j).

Definition subspace_inclusion
  : ContMap Subspace X
  := initial_leg (λ _ : unit, X) (λ _, j) tt.

Definition subspace_lift {Z : TopSpace}
    (f : ContMap Z X) (h : ∀ z, U (f z))
  : ContMap Z Subspace.
Proof.
  refine (MakeContMap (subset_pair_resp f h) _).
  apply (snd (initial_continuous (λ _ : unit, X) (λ _, j) _)).
  intros []. constructor. intros V k.
  exact (open_preimage (f := f) k).
Defined.

Lemma subspace_lift_unique {Z : TopSpace} (f : ContMap Z X)
    (h : ∀ z, U (f z)) (g : Hom[TopCat] Z Subspace)
    (E : ∀ z, subspace_inclusion (g z) ≈S f z)
  : g ≈ subspace_lift f h.
Proof. exact E. Qed.

End Subspaces.

(** Equivalent predicates determine homeomorphic subspaces.
    Both maps preserve the underlying point. *)

(** 等价的谓词确定同胚的子空间。两个方向都保持底层点。 *)

Definition Subspace_iso {X : TopSpace} {U V : X → Type}
    (e : ∀ x, U x ↔ V x)
  : Subspace U ≅[TopCat] Subspace V.
Proof.
  exists (subspace_lift V (subspace_inclusion U)
    (λ x, fst (e x.1) x.2)),
    (subspace_lift U (subspace_inclusion V)
      (λ x, snd (e x.1) x.2)).
  split; intro x; exact (reflexivity x.1).
Defined.

(** ** Quotients

    Enlarge the given equality by the requested identifications.
    The projection and descent act on unchanged representatives. *)

(** ** 商空间

    在原相等上添加指定的识别关系。投影与下降均保留原代表元。 *)

Section Quotients.
Context {X : TopSpace} (R : X → X → Type).
Let rel (x y : X) := ((x ≈S y) + R x y)%type.

#[program]
Definition quotient_resp
  : X →r GeneratedS X rel
  := MakeFunS_resp {|resp_func x := x|}.
Next Obligation.
  intros x y e. exact (closure_step (inl e)).
Qed.

Definition QuotientSpace
  : TopSpace
  := FinalSpace (λ _ : unit, X) (λ _, quotient_resp).

Definition quotient_proj
  : ContMap X QuotientSpace
  := final_leg (λ _ : unit, X) (λ _, quotient_resp) tt.

Lemma quotient_identifies {x y : X} (h : R x y)
  : quotient_proj x ≈S quotient_proj y.
Proof. exact (closure_step (inr h)). Qed.

Definition quotient_desc {Z : TopSpace} (f : ContMap X Z)
    (h : ∀ x y, R x y → f x ≈S f y)
  : ContMap QuotientSpace Z.
Proof.
  assert (k : ∀ x y, rel x y → f x ≈S f y).
  { intros x y [e|r].
    - exact (func_proper f x y e).
    - exact (h x y r). }
  refine (MakeContMap (generated_resp f k) _).
  apply (snd (final_continuous (λ _ : unit, X)
    (λ _, quotient_resp) _)).
  intros []. constructor. intros V v.
  exact (open_preimage (f := f) v).
Defined.

Lemma quotient_desc_unique {Z : TopSpace} (f : ContMap X Z)
    (h : ∀ x y, R x y → f x ≈S f y)
    (g : Hom[TopCat] QuotientSpace Z)
    (E : ∀ x, g (quotient_proj x) ≈S f x)
  : g ≈ quotient_desc f h.
Proof. exact E. Qed.

End Quotients.
