From Cats.Logic.Kripke Require Export Modality.

#[local]
Open Scope kripke_scope.

(** * Bounded Morphisms

    A map preserves edges and lifts successors up to the
    target's specified equality. The lifting operation retains
    both the source successor and its edge. *)

(** * 有界态射

    映射保持边，并在目标的指定相等意义下提升后继。
    提升操作保留源中的后继及到达它的边。 *)

Minks.Mixin IsBoundedMorphism (K L : KripkeFrame) (f : K →r L)
  :=
  { access_forth (x y : K) : access x y → access (f x) (f y)
  ; access_back (x : K) (z : L)
    : access (f x) z → ∃ y, access x y ∧ f y ≈S z
  }.

Arguments access_forth {_ _ _ _ _ _} _.
Arguments access_back {_ _ _ _ _ _} _.

Minks.Struct BoundedMorphism (K L : KripkeFrame)
  over  worldMap : FunS_resp K L
  with  isBoundedMorphism : IsBoundedMorphism [K, L, worldMap].

Arguments MakeBoundedMorphism {_ _} & _ _.

#[global]
Instance id_resp_IsBoundedMorphism (K : KripkeFrame)
  : IsBoundedMorphism K K id_resp.
Proof.
  constructor.
  - exact (λ _ _ a, a).
  - intros x y a. exact (y; (a, reflexivity y)).
Defined.

#[global]
Instance comp_resp_IsBoundedMorphism {K L M : KripkeFrame}
    (g : L →r M) (f : K →r L)
    `{!IsBoundedMorphism L M g} `{!IsBoundedMorphism K L f}
  : IsBoundedMorphism K M (g ∘r f).
Proof.
  constructor.
  - intros x y a.
    exact (access_forth (f := g) (access_forth (f := f) a)).
  - intros x z a.
    destruct (access_back (f := g) a) as [y [b e]].
    destruct (access_back (f := f) b) as [w [c h]].
    exists w. split; [exact c|].
    exact (transitivity (func_proper g _ _ h) e).
Defined.

(** ** Inverse Images of Modal Predicates

    Forth transports an edge directly. Back lifts it and
    transports predicate membership along the resulting
    equality. No assumption about persistence is required. *)

(** ** 模态谓词的原像

    正向条件直接传递边。反向条件提升边，再沿得到的相等传递
    谓词的隶属见证。两者均无须假设持久性。 *)

Section InverseImage.
Context {K L : KripkeFrame} (f : K →r L)
  `{!IsBoundedMorphism K L f}
  (P : L → Type) `{!Proper ([≈S] ==> iffT) P}.

Definition box_preimage (x : K)
  : (□[L] P) (f x) ↔ (□[K] (λ y, P (f y))) x.
Proof.
  split.
  - intros h y a. exact (h (f y) (access_forth (f := f) a)).
  - intros h z a. destruct (access_back (f := f) a) as [y [b e]].
    rewrite <- e. exact (h y b).
Defined.

Definition diamond_preimage (x : K)
  : (◇[L] P) (f x) ↔ (◇[K] (λ y, P (f y))) x.
Proof.
  split.
  - intros [z [a p]].
    destruct (access_back (f := f) a) as [y [b e]].
    exists y. split; [exact b|]. rewrite e. exact p.
  - intros [y [b p]]. exists (f y).
    exact (access_forth (f := f) b, p).
Defined.

End InverseImage.
