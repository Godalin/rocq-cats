From Cats Require Export
  Cat.Monoidal.Free
  Cat.Monoidal.Transport
  Instance.Set.LaxApplicative.
From Cats Require Import
  Cat.Product.Core
  Cat.Monoidal.Cartesian
  Cat.Monoidal.Natural
  Instance.Set.Colimit
  Instance.Set.Distribution
  Instance.Set.Terminal.
From Cats.Set Require Import
  Constant.

Local Open Scope monoidal_scope.
Local Open Scope applicative_scope.

(** * Writer Applicatives

    A product with a fixed log type is a functor. A monoid on logs
    gives ordered pairing. Free logs give the free Applicative for
    this generator without a Day family over all setoids. *)

(** * Writer Applicative

    与固定日志类型作积是一个函子。日志上的幺半群给出有序配对。
    自由日志给出这一生成元的自由 Applicative，无须全体广集上的 Day 族。 *)

Section Writer.
Universes u p.
Let C := SetCat@{u p _ _}.
Context (W : MonoidObj C).

Definition WriterF : Fct C C := ProductLF W.

Program Definition WriterTensorN
  : tensorF ∘F (WriterF ×F WriterF) ⇒ WriterF ∘F tensorF
  :=
  MakeNat {|nt '(X,Y) :=
      MakeFunS_resp {|resp_func '((w,x),(v,y)) := (m[W] (w,v),(x,y))|}
  |} {|nat_naturality := _|}.
Next Obligation.
  intros [[w x] [v y]] [[w' x'] [v' y']] [[H E] [K D]].
  split; [apply func_proper |]; now split.
Qed.
Next Obligation.
  destruct X, Y, f. intros [[w x] [v y]]. reflexivity.
Qed.

Program Definition WriterLax : LaxMonoidalFct C C
  := MakeLaxMonoidalFct WriterF
    {|lax_unit := MakeFunS_resp {|resp_func x := (e[W] x, x)|}
    ; lax_tensorN := WriterTensorN
    |}.
Next Obligation. intros [] [] _. split; [reflexivity | exact tt]. Qed.
Next Obligation.
  intros [[] [w x]]. split; [| reflexivity].
  exact (monoid_obj_unit_l (isMonoidObj W) (tt,w)).
Qed.
Next Obligation.
  intros [[w x] []]. split; [| reflexivity].
  exact (monoid_obj_unit_r (isMonoidObj W) (w,tt)).
Qed.
Next Obligation.
  intros [[[w x] [v y]] [t z]]. split; [| reflexivity].
  exact (monoid_obj_assoc (isMonoidObj W) ((w,v),t)).
Qed.

Definition WriterA : Applicative C := SetLaxA WriterLax.

End Writer.

(** ** Interpreting a Log

    Inspect a transformation at the singleton. Naturality recovers
    every component by changing the result and retaining the log. *)

(** ** 解释日志

    在单点处考察变换。由自然性，只需更换结果并保留日志即可恢复所有分量。 *)

Section Interpretation.
Universes u p.
Let C := SetCat@{u p _ _}.
Context (B : Applicative C).

Definition LogMonoid := LaxMonoidObj B (UnitMonoidObj C).

Context {G : C}.

Program Definition log_value (f : ProductLF G ⇒ B) : G →r B UnitS
  := MakeFunS_resp {|resp_func w := f UnitS (w,tt)|}.
Next Obligation.
  intros x y E. apply func_proper. split; [exact E | exact tt].
Qed.

Program Definition LogN (g : G →r B UnitS) : ProductLF G ⇒ B
  := MakeNat
    {|nt X := MakeFunS_resp
      {|resp_func '(w,x) := set_pure_map B (g w) X x|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros [w x] [v y] [E H].
  transitivity (set_pure_map B (g w) X y).
  - exact (@func_proper _ _ (set_pure_map B (g w) X) x y H).
  - exact (@func_proper _ _ (fmap B (const[UnitS] y)) _ _
      (@func_proper _ _ g w v E)).
Qed.
Next Obligation.
  intros [w x]. exact (nat_naturality (SetPureN B (g w)) f x).
Qed.

Lemma log_natural (f : ProductLF G ⇒ B)
  : f ≈N LogN (log_value f).
Proof.
  intros X [w x]. exact (nat_naturality f (const[UnitS] x) (w,tt)).
Qed.

End Interpretation.

(** ** Preservation in Both Directions

    The log of a computation with singleton result lies in the
    transported unit monoid. Pairing results concatenates their logs. *)

(** ** 双向保持性

    单点结果的计算日志属于传输后的单位幺半群。配对结果时依次连接日志。 *)

Section Homomorphisms.
Universes u p.
Let C := SetCat@{u p _ _}.
Context (W : MonoidObj C) (B : Applicative C).

Program Definition LogInclusion : MonoidHomS W (LogMonoid (WriterA W))
  := (MakeFunS_resp {|resp_func w := (w,tt)|}; _).
Next Obligation. intros x y E. split; [exact E | exact tt]. Qed.
Next Obligation.
  split.
  - intros []. split; [reflexivity | exact tt].
  - intros [x y]. split; [reflexivity | exact tt].
Qed.

Lemma log_value_hom (f : WriterA W ⇒ B)
    (H : is_applicative_hom (WriterA W) B f)
  : is_monoid_hom W (LogMonoid B) (log_value B f).
Proof.
  pose (h := fst (set_applicative_hom_lax (WriterA W) B f) H).
  exact (monoid_hom_comp (LaxMonoidN f h (UnitMonoidObj C)) LogInclusion).2.
Qed.

Lemma log_hom (g : Hom[C] W (B UnitS)) (H : is_monoid_hom W (LogMonoid B) g)
  : is_applicative_hom (WriterA W) B (LogN B g).
Proof.
  apply (snd (set_applicative_hom_lax (WriterA W) B _)).
  destruct H as [Hu Hm]. split.
  - intros []. transitivity (g (e[W] tt)).
    + exact (set_pure_unit B (g (e[W] tt)) tt).
    + transitivity (fmap B id[UnitS] (φ₀[B] tt)).
      * exact (Hu tt).
      * exact (@fmap_id _ _ _ _ (@isFct C C B) UnitS (φ₀[B] tt)).
  - intros X Y [[w x] [v y]].
    pose (k := (π2 : UnitS ×S UnitS →r UnitS)).
    pose (z := φ₂[B; UnitS; UnitS] (g w,g v)).
    transitivity (fmap B (const[UnitS] (x,y)) (fmap B k z)).
    + exact (@func_proper _ _ (fmap B (const[UnitS] (x,y))) _ _ (Hm (w,v))).
    + transitivity (fmap B (const[UnitS] (x,y) ∘r k) z).
      * symmetry. exact (@fmap_comp _ _ _ _ (@isFct C C B) _ _ _ _ _ z).
      * transitivity (fmap B (const[UnitS] x × const[UnitS] y) z).
        -- refine (@fmap_proper _ _ _ _ (@isFct C C B) _ _ _ _ _ z).
           intros [[] []]. split; reflexivity.
        -- symmetry. exact (lax_tensor_natural B (const[UnitS] x)
             (const[UnitS] y) (g w,g v)).
Qed.

End Homomorphisms.

(** ** Free Logs

    For any setoid of letters, the countable sum of its finite powers
    exists at the same common bound. Interpret a letter using the
    supplied transformation at the singleton and fold its log. *)

(** ** 自由日志

    给定字母广集，在相同的公共宇宙界上取有限幂的可数余积。
    用给定变换在单点处的分量解释每个字母，再折叠日志。 *)

Section Logs.
Universe u.
Let C := SetCat@{u u _ _}.
Context (G : C).

Definition LogWords : HasWordSum G.
Proof.
  pose (H := SetCat_IndexedCoproductColimit (DiscreteF (TensorPower G))).
  refine (WordsOfCoproduct G (HC := H) _ _).
  - intros P W i S. exact (set_sum_l S G).
  - intros P W i S. exact (set_sum_r S _).
Defined.

Local Existing Instance LogWords.

Definition FreeWriterA : Applicative C := WriterA (FreeMonoidObj G).

Program Definition free_writer_inj : ProductLF G ⇒ FreeWriterA
  := MakeNat {|nt X := word_single G × id[X]|} {|nat_naturality := _|}.
Next Obligation. intros [w x]. split; [apply closure_refl | reflexivity]. Qed.

Context (B : Applicative C) (f : ProductLF G ⇒ B).

Definition free_writer_extend
  : ∃ h : FreeWriterA ⇒ B,
      is_unique (λ h, is_applicative_hom FreeWriterA B h ∧
        (h ∘Nv free_writer_inj) ≈N f) h.
Proof.
  pose (g := word_fold (LogMonoid B) (log_value B f)).
  exists (LogN B g). refine {|this := _; that := _|}.
  - split.
    + exact (log_hom (FreeMonoidObj G) B g (word_fold_hom _ _)).
    + intros X [w x]. symmetry.
      transitivity (LogN B (log_value B f) X (w,x)).
      * exact (log_natural B f X (w,x)).
      * symmetry. exact (@func_proper _ _ (fmap B (const[UnitS] x)) _ _
          (word_fold_single (LogMonoid B) (log_value B f) w)).
  - intros h [H E].
    assert (K : log_value B h ∘r word_single G ≈S log_value B f).
    { intro w. exact (E UnitS (w,tt)). }
    pose proof (word_fold_unique (LogMonoid B) (log_value B f)
      (log_value B h) (log_value_hom (FreeMonoidObj G) B h H) K) as L.
    intros X [w x]. transitivity (LogN B (log_value B h) X (w,x)).
    + exact (log_natural B h X (w,x)).
    + exact (@func_proper _ _ (fmap B (const[UnitS] x)) _ _ (L w)).
Defined.

End Logs.
