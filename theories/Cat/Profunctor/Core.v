From Cats Require Export
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural.
From Cats Require Import
  Cat.Core
  Instance.Set.Core.

(** * Setoid-Valued Profunctors

    A profunctor is exactly an existing mixed-variance functor: contravariant
    in its input category and covariant in its output category. Reuse that
    bundle and its object-map coercion; no second data or law record is
    introduced. Value carriers and equality witnesses remain independent. *)

(** * 广集值 Profunctor

    Profunctor 恰为已有的混合变元函子：输入范畴反变，输出范畴协变。复用该
    打包及对象映射强制转换，不新增第二份数据或定律记录。值载体与相等见证
    的层级保持独立。 *)

Definition Prof@{u p +} (C D : Cat)
  : Type
  := Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _}).

(** Ordinary natural transformations and their designated pointwise equality
    already form the required category; neither ends nor coends are needed. *)

(** 通常自然变换及其指定逐点相等已组成所需范畴，不要求 end 或 coend。 *)

Definition ProfCat@{u p +} (C D : Cat)
  : Cat
  := FctCat ((C^op) ×C D) (SetCat@{u p _ _ _ _ _}).

Declare Scope prof_scope.
Delimit Scope prof_scope with profunctor.

(** ** Actions of a Fixed Profunctor

    Fix the profunctor for its two-sided action and both restrictions. *)

(** ** 固定 Profunctor 的作用

    固定同一个 profunctor，定义其双侧作用以及两个单侧限制。 *)

Section ProfActions.
Context {C D : Cat} (P : Prof C D).

(** Preprocess an input and postprocess an output. The input arrow points
    from the new input to the old input. Respectfulness is inherited. *)

(** 预处理输入并后处理输出；输入箭头从新输入指向旧输入，尊重性由函子继承。 *)

Definition prof_dimap {X X' : C} {Y Y' : D}
    (f : Hom X' X) (g : Hom Y Y')
  : P (X,Y) →r P (X',Y')
  := fmap P (X := (X,Y)) (Y := (X',Y')) (f,g).

(** Input-only action keeps the output object fixed. *)

(** 仅输入作用保持输出对象不变。 *)

Definition prof_lmap {Y : D} {X X' : C} (f : Hom X' X)
  : P (X,Y) →r P (X',Y)
  := prof_dimap f id[Y].

(** Output-only action keeps the input object fixed. *)

(** 仅输出作用保持输入对象不变。 *)

Definition prof_rmap {X : C} {Y Y' : D} (g : Hom Y Y')
  : P (X,Y) →r P (X,Y')
  := prof_dimap id[X] g.

End ProfActions.

Notation "'dimap[' P ';' f ';' g ']'"
  := (prof_dimap P f g)
  (at level 0, format "dimap[ P ;  f ;  g ]")
  : prof_scope.

Notation "'lmap[' P ';' f ']'"
  := (prof_lmap P f)
  (at level 0, format "lmap[ P ;  f ]")
  : prof_scope.

Notation "'rmap[' P ';' g ']'"
  := (prof_rmap P g)
  (at level 0, format "rmap[ P ;  g ]")
  : prof_scope.

Local Open Scope prof_scope.

(** ** Acting on Input and Output Arrows

    Fix a profunctor between named categories. Read the two-variable action
    from its existing functor map. One-sided restrictions and interchange
    reuse the product-coordinate theory, without new naturality axioms. *)

(** ** 对输入与输出箭头的作用

    固定具名范畴间的 profunctor，从已有函子映射读取双变量作用。单侧限制及
    交换律复用积坐标理论，不增加新的自然性公理。 *)

Section Actions.
Universes u p.
Context {C D : Cat}
  (P : Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _})).

(** Changing either arrow by specified equality changes no result. *)

(** 将任一箭头换为指定相等的箭头，不改变结果。 *)

Global Instance prof_dimap_proper {X X' : C} {Y Y' : D}
  : Proper (≈[X',X] ==> ≈[Y,Y'] ==> FunEq)
      (prof_dimap P).
Proof.
  intros f f' E g g' H.
  apply (fmap_proper (obj := P) (X := (X,Y)) (Y := (X',Y'))
    (f,g) (f',g')). split; assumption.
Qed.

(** Identity preprocessing and postprocessing leave the value unchanged. *)

(** 恒等预处理及后处理保持值不变。 *)

Lemma prof_dimap_id (X : C) (Y : D)
  : dimap[P; id[X]; id[Y]] ≈f id_resp.
Proof. exact (fmap_id (obj := P) (X := (X,Y))). Qed.

(** Input composition reverses its action order; output composition keeps
    its ordinary order. Both are the original product-functor law. *)

(** 输入复合反转作用顺序，输出复合保持通常顺序；二者均为原积函子定律。 *)

Lemma prof_dimap_comp {X X' X'' : C} {Y Y' Y'' : D}
    (f : Hom X' X) (f' : Hom X'' X')
    (g : Hom Y Y') (g' : Hom Y' Y'')
  : dimap[P; f ∘ f'; g' ∘ g]
    ≈f dimap[P; f'; g'] ∘r dimap[P; f; g].
Proof.
  exact (fmap_comp (obj := P)
    (X := (X,Y)) (Y := (X',Y')) (Z := (X'',Y''))
    (f',g') (f,g)).
Qed.

(** An input arrow gives a natural comparison of the output diagrams. *)

(** 输入箭头给出输出图式的自然比较。 *)

Definition ProfLmapN {X X' : C} (f : Hom X' X)
  : AtLF P X ⇒ AtLF P X'
  := ProductFirstAtN P f.

(** An output arrow gives a natural comparison of the input diagrams. *)

(** 输出箭头给出输入图式的自然比较。 *)

Definition ProfRmapN {Y Y' : D} (g : Hom Y Y')
  : AtRF P Y ⇒ AtRF P Y'
  := ProductAtN P g.

(** The input restriction respects specified arrow equality. *)

(** 输入限制保持指定箭头相等。 *)

Global Instance prof_lmap_proper {Y : D} {X X' : C}
  : Proper (≈[X',X] ==> FunEq) (prof_lmap P (Y := Y)).
Proof.
  intros f f' E.
  apply prof_dimap_proper; [exact E|reflexivity].
Qed.

(** The output restriction respects specified arrow equality. *)

(** 输出限制保持指定箭头相等。 *)

Global Instance prof_rmap_proper {X : C} {Y Y' : D}
  : Proper (≈[Y,Y'] ==> FunEq) (prof_rmap P (X := X)).
Proof.
  intros g g' E.
  apply prof_dimap_proper; [reflexivity|exact E].
Qed.

(** Identity input action is the identity map. *)

(** 恒等输入作用为恒等映射。 *)

Lemma prof_lmap_id (X : C) (Y : D)
  : lmap[P; id[X]] ≈f (id_resp (X := P (X,Y))).
Proof. exact (prof_dimap_id X Y). Qed.

(** Identity output action is the identity map. *)

(** 恒等输出作用为恒等映射。 *)

Lemma prof_rmap_id (X : C) (Y : D)
  : rmap[P; id[Y]] ≈f (id_resp (X := P (X,Y))).
Proof. exact (prof_dimap_id X Y). Qed.

(** Preprocessing is contravariantly functorial. *)

(** 预处理具有反变函子性。 *)

Lemma prof_lmap_comp {X X' X'' : C} (Y : D)
    (f : Hom X' X) (f' : Hom X'' X')
  : lmap[P; f ∘ f']
    ≈f lmap[P; f'] ∘r prof_lmap P (Y := Y) f.
Proof.
  exact (fmap_comp (obj := AtRF P Y) f' f).
Qed.

(** Postprocessing is covariantly functorial. *)

(** 后处理具有协变函子性。 *)

Lemma prof_rmap_comp (X : C) {Y Y' Y'' : D}
    (g : Hom Y Y') (g' : Hom Y' Y'')
  : rmap[P; g' ∘ g]
    ≈f rmap[P; g'] ∘r prof_rmap P (X := X) g.
Proof.
  exact (fmap_comp (obj := AtLF P X) g' g).
Qed.

(** The two actions commute by naturality of the input comparison. *)

(** 两个作用由输入比较的自然性交换。 *)

Lemma prof_interchange {X X' : C} {Y Y' : D}
    (f : Hom X' X) (g : Hom Y Y')
  : lmap[P; f] ∘r rmap[P; g]
    ≈f rmap[P; g] ∘r lmap[P; f].
Proof. exact (nat_naturality (ProfLmapN f) g). Qed.

(** A two-sided action first postprocesses, then preprocesses. *)

(** 双侧作用可先后处理，再预处理。 *)

Lemma prof_dimap_l_r {X X' : C} {Y Y' : D}
    (f : Hom X' X) (g : Hom Y Y')
  : dimap[P; f; g]
    ≈f lmap[P; f] ∘r rmap[P; g].
Proof. exact (product_at_map P f g). Qed.

(** The commuting actions also allow the reverse evaluation order. *)

(** 交换的两个作用也允许相反求值顺序。 *)

Lemma prof_dimap_r_l {X X' : C} {Y Y' : D}
    (f : Hom X' X) (g : Hom Y Y')
  : dimap[P; f; g]
    ≈f rmap[P; g] ∘r lmap[P; f].
Proof.
  rewrite prof_dimap_l_r.
  exact (prof_interchange f g).
Qed.

End Actions.

(** ** Natural Transformations and Reindexing

    Keep the same value carrier/equality levels. A profunctor transformation
    is the existing natural transformation. Reindex both categories using
    ordinary composition and opposite/product functors; no coends or
    relation between the two categories' sizes are imposed. *)

(** ** 自然变换与重索引

    保持相同值载体／相等层级，profunctor 变换就是已有自然变换。使用通常复合、
    反函子及积函子在两个范畴上重索引，不要求 coend 或两范畴大小间的次序。 *)

Section Reindexing.
Universes u p.
Context {C D C' D' : Cat}.
Context (F : Fct C' C) (G : Fct D' D).

(** Precompose independently in both arguments. *)

(** 独立地在两个变元上预合成。 *)

Definition ProfReindex
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _}))
  : Prof C' D'
  := P ∘F (F^opF ×F G).

(** Reindexed action is the original action on the two mapped arrows. *)

(** 重索引后的作用，是原作用施于两个映射后的箭头。 *)

Lemma prof_reindex_dimap
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _}))
    {X X' : C'} {Y Y' : D'}
    (f : Hom X' X) (g : Hom Y Y')
  : dimap[ProfReindex P; f; g]
    ≈f dimap[P; fmap F f; fmap G g].
Proof. reflexivity. Qed.

(** Reindex transformations by the existing right whiskering operation. *)

(** 通过已有右须化运算重索引变换。 *)

Definition ProfReindexN
    {P Q : Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _})} (α : P ⇒ Q)
  : ProfReindex P ⇒ ProfReindex Q
  := α ∘Nr (F^opF ×F G).

(** Right whiskering retains chosen natural inverses. *)

(** 右须化保留选定自然逆。 *)

Definition prof_reindex_iso
    {P Q : Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _})}
    (α : P ⇒ Q) (Hα : α ⦂ P ≅N Q)
  : ProfReindexN α ⦂ ProfReindex P
    ≅N ProfReindex Q
  := nat_whisker_r_iso α (F^opF ×F G) Hα.

(** Restrict the existing horizontal-composition functor at this precomposition.
    Its laws and specified equality come from that functor category. *)

(** 在此预合成处限制已有水平复合函子；其定律及指定相等来自该函子范畴。 *)

Definition ProfReindexF
  : Fct (ProfCat C D) (ProfCat C' D')
  := AtRF (CompNF (C'^op ×C D') (C^op ×C D)
        (SetCat@{u p _ _ _ _ _}))
      (F^opF ×F G).

(** The inherited functor action agrees with right whiskering in natural
    equality; the comparison does not identify transformation records. *)

(** 继承的函子作用按自然相等与右须化一致，不识别变换记录。 *)

Lemma prof_reindex_map
    {P Q : Fct ((C^op) ×C D) (SetCat@{u p _ _ _ _ _})}
    (α : P ⇒ Q)
  : fmap ProfReindexF α ≈N ProfReindexN α.
Proof.
  intros [X Y] h.
  change (α (F X,G Y) (fmap P
    (@Cat.Core.id ((C^op) ×C D) (F X,G Y)) h)
      ≈S α (F X,G Y) h).
  apply (@func_proper _ _ (α (F X,G Y))).
  exact (fmap_id (obj := P) (X := (F X,G Y)) h).
Qed.

End Reindexing.

(** Natural transformations commute with the two-sided action, on the same
    underlying component family. No separate profunctor homomorphism is
    stored. *)

(** 自然变换与双侧作用交换，沿用同一底层分量族；不另存 profunctor 同态。 *)

Lemma prof_natural {C D : Cat}
    {P Q : Fct ((C^op) ×C D) SetCat}
    (α : P ⇒ Q) {X X' : C} {Y Y' : D}
    (f : Hom X' X) (g : Hom Y Y')
  : α (X',Y') ∘r dimap[P; f; g]
    ≈f dimap[Q; f; g] ∘r α (X,Y).
Proof.
  exact (nat_naturality α (X := (X,Y)) (Y := (X',Y')) (f,g)).
Qed.
