From Cats Require Export
  Cat.Profunctor.Strength
  Cat.Coend.Core.
From Cats Require Import
  Cat.Core
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.

Local Open Scope prof_scope.

(** * Composition through Specified Coends

    Compose [P] from [C] to [D] followed by [Q] from [D] to [E]. A
    representative consists of a [P] value followed by a [Q] value, sharing
    an intermediate object of [D]. Only coends of that particular kernel
    family are required. No strength or size-based existence is implicit. *)

(** * 通过指定 coend 复合

    先用从 [C] 到 [D] 的 [P]，再用从 [D] 到 [E] 的 [Q]。代表由一个 [P] 值及
    随后的 [Q] 值组成，共用 [D] 的中间对象。只要求这一特定核族的 coend，
    不隐含强度或由大小得到的存在性。 *)

(** Separate the contravariant [Q] index from the covariant [P] index.
    One-sided restrictions and pointwise products supply all functor laws. *)

(** 分离 [Q] 的逆变指标与 [P] 的协变指标；单侧限制及逐点积提供全部函子律。 *)

Definition ProfCompKernel@{u p +} {C D E : Cat}
    (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _}))
    (X : C) (Z : E)
  : Fct ((D^op) ×C D) (SetCat@{u p _ _})
  := @PointwiseProductF _ SetCat SetCat_HasProduct
      (AtLF P X ∘F π2F (D^op) D) (AtRF Q Z ∘F π1F (D^op) D).

(** ** Changing the Outer Boundaries

    Fix two composable profunctors. Input preprocessing acts on [P]; output
    postprocessing acts on [Q]. Their natural transformations are inherited
    from the existing single-coordinate comparisons and pointwise product. *)

(** ** 改变外部边界

    固定两个可复合 profunctor，输入预处理作用于 [P]，输出后处理作用于 [Q]。
    相应自然变换继承自已有单坐标比较及逐点积。 *)

Section Boundaries.
Universes u p.
Context {C D E : Cat}.
Context (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _})).
Context (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})).

(** Reindex the two outer ends without changing the intermediate index. *)

(** 重索引外部两端，保持中间指标不变。 *)

Definition ProfCompBoundaryN {X X' : C} {Z Z' : E}
    (f : Hom X' X) (g : Hom Z Z')
  : ProfCompKernel Q P X Z ⇒ ProfCompKernel Q P X' Z'
  := @PointwiseProductN _ SetCat SetCat_HasProduct _ _ _ _
      (ProfLmapN P f ∘Nr π2F (D^op) D)
      (ProfRmapN Q g ∘Nr π1F (D^op) D).

(** Boundary changes respect the two categories' specified arrow equality. *)

(** 边界改变保持两个范畴指定的箭头相等。 *)

Global Instance prof_comp_boundary_proper
    {X X' : C} {Z Z' : E}
  : Proper (@HomEq C X' X ==> @HomEq E Z Z' ==> NatEq)
      (@ProfCompBoundaryN X X' Z Z').
Proof.
  intros f f' H g g' K [A B] [x y]. split.
  - exact (@prof_lmap_proper C D P B X X' f f' H x).
  - exact (@prof_rmap_proper D E Q A Z Z' g g' K y).
Defined.

(** Identity changes are the original one-sided identity maps. *)

(** 恒等改变就是原单侧恒等映射。 *)

Lemma prof_comp_boundary_id (X : C) (Z : E)
  : ProfCompBoundaryN id[X] id[Z] ≈N IdN.
Proof.
  intros [A B] [x y]. split.
  - exact (prof_lmap_id P X B x).
  - exact (prof_rmap_id Q A Z y).
Defined.

(** Outer composition reverses the input action and preserves output order. *)

(** 外部复合反转输入作用顺序，保持输出顺序。 *)

Lemma prof_comp_boundary_comp
    {X X' X'' : C} {Z Z' Z'' : E}
    (f : Hom X' X) (f' : Hom X'' X')
    (g : Hom Z Z') (g' : Hom Z' Z'')
  : ProfCompBoundaryN (f ∘ f') (g' ∘ g)
      ≈N (ProfCompBoundaryN f' g' ∘Nv ProfCompBoundaryN f g).
Proof.
  intros [A B] [x y]. split.
  - exact (prof_lmap_comp P B f f' x).
  - exact (prof_rmap_comp Q A g g' y).
Defined.

End Boundaries.

(** Select only coends indexed by these outer boundaries. This is additional
    chosen data, not a global completeness or full self-indexing assumption. *)

(** 只选择由这些外部边界索引的 coend；这是额外选定数据，不是全局余完备或完整自索引假设。 *)

Minks.Mixin HasProfComp@{u p +} (C D E : Cat)
    (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _}))
  :=
  { hasProfCompCoend (X : C) (Z : E)
      :: HasCoend (SetCat@{u p _ _}) (ProfCompKernel Q P X Z)
  }.

(** ** The Composite Profunctor

    Assume just the indicated family of coends. The existing coend-map
    identity, composition and equality laws assemble the mixed-variance
    functor on the outer categories. *)

(** ** 复合 Profunctor

    只假设所指核族的 coend，利用已有 coend 映射的恒等、复合及相等定律，
    组装外部范畴上的混合变元函子。 *)

Section ChosenComposition.
Universes u p.
Context {C D E : Cat}.
Context (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _})).
Context (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})).
Context `{HC : !HasProfComp C D E Q P}.

(** The composite is written [Q] after [P]; representatives run [P] then [Q]. *)

(** 复合写作 [Q] 在 [P] 之后；代表的执行顺序为先 [P] 再 [Q]。 *)

Program Definition ProfComp
  : Fct ((C^op) ×C E) (SetCat@{u p _ _})
  := MakeFct
    {|fobj XZ := coend[ProfCompKernel Q P (fst XZ) (snd XZ)]
    ; fmap XZ XZ' fg := coend_map (ProfCompBoundaryN Q P
        (fst fg) (snd fg))
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros [f g] [f' g'] [H K].
  apply (@coend_map_proper D SetCat).
  exact (@prof_comp_boundary_proper C D E Q P _ _ _ _ f f' H g g' K).
Qed.
Next Obligation.
  transitivity (coend_map (IdN
    (F := ProfCompKernel Q P (fst X) (snd X)))).
  - apply (@coend_map_proper D SetCat). apply prof_comp_boundary_id.
  - apply (@coend_map_id D SetCat).
Qed.
Next Obligation.
  transitivity (coend_map (ProfCompBoundaryN Q P (fst f) (snd f)
    ∘Nv ProfCompBoundaryN Q P (fst g) (snd g))).
  - apply (@coend_map_proper D SetCat). apply prof_comp_boundary_comp.
  - apply (@coend_map_comp D SetCat).
Qed.

End ChosenComposition.

Infix "∘Pr" := ProfComp (at level 40, left associativity)
  : prof_scope.

(** ** Generators and Descent of Profunctor Composition

    A value pair is inserted at its intermediate object. The coend glues
    output substitution in [P] to input substitution in [Q]. At fixed outer
    boundaries only that single coend is needed, not a complete family. *)

(** ** Profunctor 复合的生成元与下降

    值对在其中间对象处注入，coend 将 [P] 的输出代入与 [Q] 的输入代入粘合。
    固定外部边界时只需该单个 coend，不要求完整核族。 *)

(** Retain the original coend injection as a respectful map on value pairs. *)

(** 保留原 coend 注入作为值对上的尊重映射。 *)

Definition prof_comp_inject@{u p +} {C D E : Cat}
    (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _}))
    {X : C} {Z : E}
    `{HC : !HasCoend SetCat (ProfCompKernel Q P X Z)} (Y : D)
  : (P (X,Y) ×S Q (Y,Z)) →r coend[ProfCompKernel Q P X Z]
  := ιcoend[ProfCompKernel Q P X Z] Y.

Notation "'ιPr[' Q ';' P ';' Y ']'" := (prof_comp_inject Q P Y)
  (at level 0, format "ιPr[ Q ;  P ;  Y ]")
  : prof_scope.

(** *** Fixed-Boundary Generators

    Fix just one selected kernel coend. Its cowedge and universal mediator
    supply gluing, extensionality and transparent descent for all respectful
    balanced operations, with the existing Type-valued witnesses. *)

(** *** 固定边界生成元

    只固定一个选定核 coend，其余楔及泛中介为全部尊重的平衡操作提供粘合、
    外延性及透明下降，使用已有 Type 值见证。 *)

Section Generators.
Universes u p.
Context {C D E : Cat}.
Context (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _})).
Context (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})).
Context {X : C} {Z : E}.
Context `{HC : !HasCoend SetCat (ProfCompKernel Q P X Z)}.

(** Moving an intermediate arrow between the two factors is the original
    cowedge equation; identity actions are removed by the functor laws. *)

(** 将中间箭头在两因子间移动，就是原余楔方程；恒等作用由函子律消去。 *)

Lemma prof_comp_gluing {Y Y' : D} (h : Hom Y Y')
    (x : P (X,Y)) (y : Q (Y',Z))
  : ιPr[Q; P; Y] (x,lmap[Q; h] y) ≈S ιPr[Q; P; Y'] (rmap[P; h] x,y).
Proof.
  transitivity (ιPr[Q; P; Y]
    (dimap[P; id[X]; id[Y]] x,lmap[Q; h] y)).
  - apply (func_proper (ιPr[Q; P; Y])). split.
    + symmetry. exact (prof_dimap_id P X Y x).
    + reflexivity.
  - transitivity (ιPr[Q; P; Y']
      (rmap[P; h] x,dimap[Q; id[Y']; id[Z]] y)).
    + exact (cowedge_comm ιcoend[ProfCompKernel Q P X Z] h (x,y)).
    + apply (func_proper (ιPr[Q; P; Y'])). split.
      * reflexivity.
      * exact (prof_dimap_id Q Y' Z y).
Defined.

(** Generator equations determine a map out of the selected composite. *)

(** 生成元方程确定从选定复合出发的映射。 *)

Lemma prof_comp_hom_ext {W : SetC}
    (f g : coend[ProfCompKernel Q P X Z] →r W)
    (H : ∀ Y, (f ∘r ιPr[Q; P; Y]) ≈f (g ∘r ιPr[Q; P; Y]))
  : f ≈f g.
Proof. exact (@coend_hom_ext D SetCat _ _ W f g H). Defined.

(** Descend a supplied cowedge using the same transparent universal map. *)

(** 用同一透明泛映射让给定余楔下降。 *)

Definition prof_comp_desc {W : SetC}
    (κ : Cowedge (ProfCompKernel Q P X Z) W)
  : coend[ProfCompKernel Q P X Z] →r W
  := coend⟨κ⟩.

(** Descent computes to the supplied operation on each generating pair. *)

(** 下降在每个生成对上计算为给定操作。 *)

Lemma prof_comp_desc_β {W : SetC}
    (κ : Cowedge (ProfCompKernel Q P X Z) W) (Y : D)
  : (prof_comp_desc κ ∘r ιPr[Q; P; Y]) ≈f κ Y.
Proof. exact (coend_β κ Y). Defined.

(** The original universal witness retains mediator uniqueness. *)

(** 原泛见证保留中介唯一性。 *)

Definition prof_comp_desc_unique {W : SetC}
    (κ : Cowedge (ProfCompKernel Q P X Z) W)
  : is_unique (λ f, ∀ Y, (f ∘r ιPr[Q; P; Y]) ≈f κ Y)
      (prof_comp_desc κ)
  := coend_desc_unique κ.

(** Reinserting all generator evaluations recovers an outgoing map. *)

(** 重新插入全部生成元求值，恢复原出射映射。 *)

Lemma prof_comp_desc_η {W : SetC}
    (f : coend[ProfCompKernel Q P X Z] →r W)
  : prof_comp_desc
      (cowedge_comp (D := SetCat) f
        ιcoend[ProfCompKernel Q P X Z]) ≈f f.
Proof. exact (@coend_η D SetCat _ _ W f). Defined.

End Generators.

(** *** Boundary Action on Generators

    Only the two endpoint coends are needed for a boundary map. A full
    composite profunctor specializes that same equation to its dimap. *)

(** *** 生成元上的边界作用

    边界映射只需要两个端点的 coend；完整复合 profunctor 将同一方程特化为 dimap。 *)

Section BoundaryInjection.
Universes u p.
Context {C D E : Cat}.
Context (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _})).
Context (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})).
Context {X X' : C} {Z Z' : E}.
Context `{HF : !HasCoend SetCat (ProfCompKernel Q P X Z)}.
Context `{HG : !HasCoend SetCat (ProfCompKernel Q P X' Z')}.

(** Each factor receives its own outer boundary map, in the same order. *)

(** 每个因子接受其自身的外部边界映射，保持原顺序。 *)

Lemma prof_comp_boundary_inject (f : Hom X' X) (g : Hom Z Z')
    (Y : D) (x : P (X,Y)) (y : Q (Y,Z))
  : coend_map (ProfCompBoundaryN Q P f g) (ιPr[Q; P; Y] (x,y)) ≈S
      ιPr[Q; P; Y] (lmap[P; f] x,rmap[Q; g] y).
Proof. exact (coend_map_β (ProfCompBoundaryN Q P f g) Y (x,y)). Defined.

End BoundaryInjection.

(** Dimap of a selected composite is exactly its boundary map on generators. *)

(** 选定复合的 dimap 在生成元上恰为其边界映射。 *)

Lemma prof_comp_dimap_inject@{u p +} {C D E : Cat}
    (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _}))
    `{HC : !HasProfComp C D E Q P}
    {X X' : C} {Z Z' : E} (f : Hom X' X) (g : Hom Z Z')
    (Y : D) (x : P (X,Y)) (y : Q (Y,Z))
  : dimap[Q ∘Pr P; f; g] (ιPr[Q; P; Y] (x,y)) ≈S
      ιPr[Q; P; Y] (lmap[P; f] x,rmap[Q; g] y).
Proof. exact (prof_comp_boundary_inject Q P f g Y x y). Defined.

(** ** Natural Maps of Profunctor Composites

    Transform both input profunctors without changing the middle category.
    Components keep the execution order [P] then [Q]; the general coend map
    supplies the induced map. Only endpoint composition choices are needed. *)

(** ** Profunctor 复合的自然映射

    变换两个输入 profunctor，保持中间范畴不变。分量保留先 [P] 再 [Q] 的执行
    顺序；一般 coend 映射提供诱导映射。只需端点处的复合选择。 *)

(** Pair the two transformation components at the separate middle indices.
    Naturality is the original naturality in each value coordinate. *)

(** 在分离的中间指标处配对两个变换分量；自然性就是各值坐标的原自然性。 *)

Program Definition ProfCompInputN@{u p +} {C D E : Cat}
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    (β : Q ⇒ Q') (α : P ⇒ P') (X : C) (Z : E)
  : ProfCompKernel Q P X Z ⇒ ProfCompKernel Q' P' X Z
  := MakeNat {|nt AB := α (X,snd AB) × β (fst AB,Z)|} {|nat_naturality := _|}.
Next Obligation.
  intros [x y]. split.
  - exact (nat_naturality α
      (X := (X,snd X0)) (Y := (X,snd Y)) (id,snd f) x).
  - exact (nat_naturality β
      (X := (fst X0,Z)) (Y := (fst Y,Z)) (fst f,id) y).
Qed.

(** *** Kernel Map Laws

    Fix the three categories and value universes. Input maps respect the
    specified natural equality, preserve identities and composition, and
    commute with the outer boundary maps by the original naturality laws. *)

(** *** 核映射定律

    固定三个范畴和值宇宙。输入映射保持指定自然相等、恒等与复合，并由原自然性
    定律与外部边界映射交换。 *)

Section InputLaws.
Universes u p.
Context {C D E : Cat}.

(** Equal transformations induce equal maps of kernels. *)

(** 相等的变换诱导相等的核映射。 *)

Global Instance prof_comp_input_proper
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    (X : C) (Z : E)
  : Proper (NatEq ==> NatEq ==> NatEq)
      (λ (β : Q ⇒ Q') (α : P ⇒ P'), ProfCompInputN β α X Z).
Proof.
  intros β β' H α α' K [A B] [x y]. split.
  - exact (K (X,B) x).
  - exact (H (A,Z) y).
Defined.

(** Input identities preserve both coordinates. *)

(** 输入恒等保持两个坐标。 *)

Lemma prof_comp_input_id
    (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _}))
    (X : C) (Z : E)
  : ProfCompInputN (IdN (F := Q)) (IdN (F := P)) X Z ≈N IdN.
Proof. intros [A B] [x y]. split; reflexivity. Defined.

(** Successive input transformations compose coordinatewise. *)

(** 连续输入变换按坐标复合。 *)

Lemma prof_comp_input_comp
    {Q Q' Q'' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' P'' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    (β' : Q' ⇒ Q'') (β : Q ⇒ Q')
    (α' : P' ⇒ P'') (α : P ⇒ P') (X : C) (Z : E)
  : ProfCompInputN (β' ∘Nv β) (α' ∘Nv α) X Z ≈N
      (ProfCompInputN β' α' X Z ∘Nv ProfCompInputN β α X Z).
Proof. intros [A B] [x y]. split; reflexivity. Defined.

(** Input transformation and outer reindexing form a commuting square. *)

(** 输入变换与外部重索引组成交换方块。 *)

Lemma prof_comp_input_boundary
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    (β : Q ⇒ Q') (α : P ⇒ P')
    {X X' : C} {Z Z' : E} (f : Hom X' X) (g : Hom Z Z')
  : (ProfCompInputN β α X' Z' ∘Nv ProfCompBoundaryN Q P f g)
      ≈N (ProfCompBoundaryN Q' P' f g ∘Nv
        ProfCompInputN β α X Z).
Proof.
  intros [A B] [x y]. split.
  - exact (prof_natural α f id[B] x).
  - exact (prof_natural β id[A] g y).
Defined.

End InputLaws.

(** The component is the general coend map. Its naturality reuses the
    commuting kernel square and coend composition, with only the two
    endpoint composition choices. Neither strength nor uniform choices
    over all profunctors are required. *)

(** 分量就是一般 coend 映射。其自然性复用核交换方块与 coend 复合，只需两个
    端点的复合选择，不要求强度或覆盖全部 profunctor 的统一选择。 *)

Program Definition ProfCompMapN@{u p +} {C D E : Cat}
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    `{HC : !HasProfComp C D E Q P}
    `{HC' : !HasProfComp C D E Q' P'}
    (β : Q ⇒ Q') (α : P ⇒ P')
  : Q ∘Pr P ⇒ Q' ∘Pr P'
  := MakeNat
    {|nt XZ := coend_map (ProfCompInputN β α (fst XZ) (snd XZ))|}
    {|nat_naturality := _|}.
Next Obligation.
  transitivity (coend_map (ProfCompInputN β α (fst Y) (snd Y)
    ∘Nv ProfCompBoundaryN Q P (fst f) (snd f))).
  - symmetry. apply (@coend_map_comp D SetCat).
  - transitivity (coend_map
      (ProfCompBoundaryN Q' P' (fst f) (snd f)
        ∘Nv ProfCompInputN β α (fst X) (snd X))).
    + apply (@coend_map_proper D SetCat). apply prof_comp_input_boundary.
    + apply (@coend_map_comp D SetCat).
Qed.

(** *** Maps between Selected Composites

    Work with explicit endpoint choices. Coend functoriality proves the
    map laws and supplies chosen natural inverses; no comparison of law
    records or equality of choice families is needed. *)

(** *** 选定复合之间的映射

    使用显式端点选择。coend 函子性证明映射定律并提供选定自然逆，不比较定律
    记录，也不要求选择族相等。 *)

Section MapLaws.
Universes u p.
Context {C D E : Cat}.

(** Composite maps respect the specified equality of both transformations. *)

(** 复合映射保持两个变换的指定相等。 *)

Global Instance prof_comp_map_proper
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    `{HC : !HasProfComp C D E Q P}
    `{HC' : !HasProfComp C D E Q' P'}
  : Proper (NatEq ==> NatEq ==> NatEq)
      (λ (β : Q ⇒ Q') (α : P ⇒ P'), ProfCompMapN β α).
Proof.
  intros β β' H α α' K [X Z].
  apply (@coend_map_proper D SetCat
    (ProfCompKernel Q P X Z) (ProfCompKernel Q' P' X Z)
    (@hasProfCompCoend C D E Q P HC X Z)
    (@hasProfCompCoend C D E Q' P' HC' X Z)).
  exact (@prof_comp_input_proper C D E Q Q' P P' X Z β β' H α α' K).
Defined.

(** Identity transformations give the identity on the same selected composite. *)

(** 恒等变换给出同一选定复合上的恒等。 *)

Lemma prof_comp_map_id
    (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
    (P : Fct ((C^op) ×C D) (SetCat@{u p _ _}))
    `{HC : !HasProfComp C D E Q P}
  : ProfCompMapN (IdN (F := Q)) (IdN (F := P)) ≈N IdN.
Proof.
  intros [X Z].
  transitivity (@coend_map D SetCat
    (ProfCompKernel Q P X Z) (ProfCompKernel Q P X Z)
    (@hasProfCompCoend C D E Q P HC X Z)
    (@hasProfCompCoend C D E Q P HC X Z) IdN).
  - apply (@coend_map_proper D SetCat). apply prof_comp_input_id.
  - apply (@coend_map_id D SetCat).
Defined.

(** Input composition is preserved with only its three endpoint choices. *)

(** 只需三个端点选择即可保持输入复合。 *)

Lemma prof_comp_map_comp
    {Q Q' Q'' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' P'' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    `{HC : !HasProfComp C D E Q P}
    `{HC' : !HasProfComp C D E Q' P'}
    `{HC'' : !HasProfComp C D E Q'' P''}
    (β' : Q' ⇒ Q'') (β : Q ⇒ Q') (α' : P' ⇒ P'') (α : P ⇒ P')
  : ProfCompMapN (β' ∘Nv β) (α' ∘Nv α)
      ≈N (ProfCompMapN β' α' ∘Nv ProfCompMapN β α).
Proof.
  intros [X Z].
  transitivity (@coend_map D SetCat
    (ProfCompKernel Q P X Z) (ProfCompKernel Q'' P'' X Z)
    (@hasProfCompCoend C D E Q P HC X Z)
    (@hasProfCompCoend C D E Q'' P'' HC'' X Z)
    (ProfCompInputN β' α' X Z ∘Nv ProfCompInputN β α X Z)).
  - apply (@coend_map_proper D SetCat). apply prof_comp_input_comp.
  - apply (@coend_map_comp D SetCat).
Defined.

(** Supplied natural inverses induce the same map construction in reverse.
    Both inverse equations use the original specified natural equality. *)

(** 给定自然逆在反向诱导同一映射构造；两条互逆方程使用原指定自然相等。 *)

Definition prof_comp_map_iso
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    `{HC : !HasProfComp C D E Q P}
    `{HC' : !HasProfComp C D E Q' P'}
    (β : Q ⇒ Q') (α : P ⇒ P') (Hβ : β ⦂ Q ≅N Q') (Hα : α ⦂ P ≅N P')
  : ProfCompMapN β α ⦂ Q ∘Pr P ≅N Q' ∘Pr P'.
Proof.
  intros [X Z]. exists (ProfCompMapN (β ^-1N Hβ) (α ^-1N Hα) (X,Z)).
  split; unfold is_linv_of, is_rinv_of.
  - transitivity (ProfCompMapN
      ((β ^-1N Hβ) ∘Nv β) ((α ^-1N Hα) ∘Nv α) (X,Z)).
    + symmetry. exact (@prof_comp_map_comp
        Q Q' Q P P' P HC HC' HC (β ^-1N Hβ) β (α ^-1N Hα) α (X,Z)).
    + transitivity (ProfCompMapN (IdN (F := Q)) (IdN (F := P)) (X,Z)).
      * exact (@prof_comp_map_proper Q Q P P HC HC
          ((β ^-1N Hβ) ∘Nv β) IdN (λ U, fst (Hβ U).2)
          ((α ^-1N Hα) ∘Nv α) IdN (λ U, fst (Hα U).2) (X,Z)).
      * exact (@prof_comp_map_id Q P HC (X,Z)).
  - transitivity (ProfCompMapN
      (β ∘Nv (β ^-1N Hβ)) (α ∘Nv (α ^-1N Hα)) (X,Z)).
    + symmetry. exact (@prof_comp_map_comp
        Q' Q Q' P' P P' HC' HC HC' β (β ^-1N Hβ) α (α ^-1N Hα) (X,Z)).
    + transitivity (ProfCompMapN (IdN (F := Q')) (IdN (F := P')) (X,Z)).
      * exact (@prof_comp_map_proper Q' Q' P' P' HC' HC'
          (β ∘Nv (β ^-1N Hβ)) IdN (λ U, snd (Hβ U).2)
          (α ∘Nv (α ^-1N Hα)) IdN (λ U, snd (Hα U).2) (X,Z)).
      * exact (@prof_comp_map_id Q' P' HC' (X,Z)).
Defined.

End MapLaws.

(** *** Input Maps on Generators and Descent

    Fix one outer boundary and just the two kernel coends. The general
    coend computation and descent laws describe transformation of every
    generating pair and every balanced outgoing operation. *)

(** *** 生成元及下降上的输入映射

    固定一个外部边界，只选取两个核的 coend。一般 coend 计算与下降定律描述
    每个生成对及每个平衡出射操作的变换。 *)

Section InputGenerators.
Universes u p.
Context {C D E : Cat}.
Context {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}.
Context {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}.
Context (β : Q ⇒ Q') (α : P ⇒ P').
Context {X : C} {Z : E}.
Context `{HC : !HasCoend SetCat (ProfCompKernel Q P X Z)}.
Context `{HC' : !HasCoend SetCat (ProfCompKernel Q' P' X Z)}.

(** Each factor receives its own transformation component, in order. *)

(** 各因子按原顺序接受各自的变换分量。 *)

Lemma prof_comp_input_inject (Y : D)
    (x : P (X,Y)) (y : Q (Y,Z))
  : coend_map (ProfCompInputN β α X Z) (ιPr[Q; P; Y] (x,y)) ≈S
      ιPr[Q'; P'; Y] (α (X,Y) x,β (Y,Z) y).
Proof. exact (coend_map_β (ProfCompInputN β α X Z) Y (x,y)). Defined.

(** Descending a transformed operation agrees with applying the input map
    followed by the original descent. Only these two kernel coends are needed. *)

(** 变换后操作的下降，等于先作用输入映射再进行原下降；只需这两个核的 coend。 *)

Lemma prof_comp_desc_input {W : SetC}
    (κ : Cowedge (ProfCompKernel Q' P' X Z) W)
  : prof_comp_desc Q P
      (cowedge_precompose κ (ProfCompInputN β α X Z))
      ≈f (prof_comp_desc Q' P' κ ∘r
        coend_map (ProfCompInputN β α X Z)).
Proof. exact (coend_desc_map (ProfCompInputN β α X Z) κ). Defined.

End InputGenerators.

(** The natural map of whole composites has that same generator equation. *)

(** 完整复合的自然映射具有同一生成元方程。 *)

Lemma prof_comp_map_inject@{u p +} {C D E : Cat}
    {Q Q' : Fct ((D^op) ×C E) (SetCat@{u p _ _})}
    {P P' : Fct ((C^op) ×C D) (SetCat@{u p _ _})}
    `{HC : !HasProfComp C D E Q P}
    `{HC' : !HasProfComp C D E Q' P'}
    (β : Q ⇒ Q') (α : P ⇒ P') (X : C) (Y : D) (Z : E)
    (x : P (X,Y)) (y : Q (Y,Z))
  : ProfCompMapN β α (X,Z) (ιPr[Q; P; Y] (x,y)) ≈S
      ιPr[Q'; P'; Y] (α (X,Y) x,β (Y,Z) y).
Proof. exact (prof_comp_input_inject β α Y x y). Defined.

(** A supplied family of composition choices gives the bifunctor. Its
    arguments follow ordinary composition order [Q,P], whereas generators
    retain execution order [P,Q]. This family is explicit and installs no
    global model or existence claim. Associators, units and coherence remain separate constructions. *)

(** 给定复合选择族得到双函子。其变元遵循通常复合顺序 [Q,P]，生成元则保留
    执行顺序 [P,Q]。该选择族是显式参数，不安装全局模型或存在断言。结合子、单位和相干仍为独立构造。 *)

Program Definition ProfCompF@{u p +} (C D E : Cat)
    (HC : ∀ (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _}))
      (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})),
      HasProfComp C D E Q P)
  : Fct (ProfCat D E ×C ProfCat C D) (ProfCat C E)
  := MakeFct
    {|fobj QP := @ProfComp C D E (fst QP) (snd QP)
        (HC (fst QP) (snd QP))
    ; fmap QP QP' βα := @ProfCompMapN C D E
        (fst QP) (fst QP') (snd QP) (snd QP')
        (HC (fst QP) (snd QP)) (HC (fst QP') (snd QP'))
        (fst βα) (snd βα)
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros [β α] [β' α'] [H K].
  exact (@prof_comp_map_proper C D E _ _ _ _ _ _ β β' H α α' K).
Qed.
Next Obligation. destruct X as [Q P]. apply prof_comp_map_id. Qed.
Next Obligation.
  destruct X as [Q P], Y as [Q' P'], Z as [Q'' P''],
    f as [β' α'], g as [β α].
  apply prof_comp_map_comp.
Qed.

(** ** Balanced Legs and Cowedges

    Fix the two profunctors and outer objects. An intermediate arrow may
    act on either factor. This ordinary balance equation is equivalent to
    the original kernel cowedge equation, without a chosen coend. *)

(** ** 平衡腿与余楔

    固定两个 profunctor 及外部对象，中间箭头可作用于任一因子。通常的平衡方程
    与原核的余楔方程等价，不需要选定 coend。 *)

Section BalancedLegs.
Universes u p.
Context {C D E : Cat}.
Context (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _})).
Context (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})).
Context {X : C} {Z : E} {W : SetC@{u p}}.

(** Every kernel cowedge balances the two one-sided intermediate actions. *)

(** 每个核余楔平衡中间指标的两个单侧作用。 *)

Lemma prof_comp_cowedge_gluing
    (κ : Cowedge (ProfCompKernel Q P X Z) W)
    {Y Y' : D} (h : Hom Y Y')
    (x : P (X,Y)) (y : Q (Y',Z))
  : κ Y (x,lmap[Q; h] y) ≈S κ Y' (rmap[P; h] x,y).
Proof.
  transitivity (κ Y (dimap[P; id[X]; id[Y]] x,lmap[Q; h] y)).
  - apply func_proper. split; [| reflexivity].
    symmetry. exact (prof_dimap_id P X Y x).
  - transitivity (κ Y' (rmap[P; h] x,dimap[Q; id[Y']; id[Z]] y)).
    + exact (cowedge_comm κ h (x,y)).
    + apply func_proper. split; [reflexivity |].
      exact (prof_dimap_id Q Y' Z y).
Defined.

(** Balanced respectful legs form a cowedge with those same legs. The
    identity actions are removed using the original profunctor laws. *)

(** 平衡的尊重腿组成具有原腿的余楔，恒等作用由原 profunctor 定律消去。 *)

Program Definition ProfCompCowedge
    (κ : ∀ Y : D, (P (X,Y) ×S Q (Y,Z)) →r W)
    (Hκ : ∀ (Y Y' : D) (h : Hom Y Y')
      (x : P (X,Y)) (y : Q (Y',Z)),
      κ Y (x,lmap[Q; h] y) ≈S κ Y' (rmap[P; h] x,y))
  : Cowedge (ProfCompKernel Q P X Z) W
  := CowedgeOf (D := SetCat) (F := ProfCompKernel Q P X Z)
      (W := W) κ _.
Next Obligation.
  intros [x y].
  transitivity (κ X0 (x,lmap[Q; f] y)).
  - apply func_proper. split; [| reflexivity].
    exact (prof_dimap_id P X X0 x).
  - transitivity (κ Y (rmap[P; f] x,y)).
    + exact (Hκ X0 Y f x y).
    + apply func_proper. split; [reflexivity |].
      symmetry. exact (prof_dimap_id Q Y Z y).
Defined.

(** Reconstructing a cowedge keeps its original components; no equality
    of the law witnesses is required. *)

(** 重构余楔保留原分量，不要求定律见证相等。 *)

Lemma prof_comp_cowedge_η
    (κ : Cowedge (ProfCompKernel Q P X Z) W)
  : ProfCompCowedge κ
      (λ Y Y' h x y, prof_comp_cowedge_gluing κ h x y) ≈CW κ.
Proof. intros Y xy. reflexivity. Defined.

End BalancedLegs.

(** ** Single-Sided Actions on Composite Generators

    Given a composition family, specialize its original dimap equation to
    one boundary at a time. Only the untouched factor's identity is removed. *)

(** ** 复合生成元上的单侧作用

    给定复合族，将原 dimap 方程分别用于一侧边界，只消去未改变因子的恒等作用。 *)

Section SingleActions.
Universes u p.
Context {C D E : Cat}.
Context (Q : Fct ((D^op) ×C E) (SetCat@{u p _ _})).
Context (P : Fct ((C^op) ×C D) (SetCat@{u p _ _})).
Context `{HC : !HasProfComp C D E Q P}.

(** Input preprocessing acts only on the first generating value. *)

(** 输入预处理只作用于第一个生成值。 *)

Lemma prof_comp_lmap_inject {X X' : C} {Z : E}
    (f : Hom X' X) (Y : D) (x : P (X,Y)) (y : Q (Y,Z))
  : lmap[Q ∘Pr P; f] (ιPr[Q; P; Y] (x,y)) ≈S
      ιPr[Q; P; Y] (lmap[P; f] x,y).
Proof.
  transitivity (ιPr[Q; P; Y] (lmap[P; f] x,rmap[Q; id[Z]] y)).
  - exact (prof_comp_dimap_inject Q P f id[Z] Y x y).
  - apply func_proper. split; [reflexivity |].
    exact (prof_rmap_id Q Y Z y).
Defined.

(** Output postprocessing acts only on the last generating value. *)

(** 输出后处理只作用于最后一个生成值。 *)

Lemma prof_comp_rmap_inject {X : C} {Z Z' : E}
    (g : Hom Z Z') (Y : D) (x : P (X,Y)) (y : Q (Y,Z))
  : rmap[Q ∘Pr P; g] (ιPr[Q; P; Y] (x,y)) ≈S
      ιPr[Q; P; Y] (x,rmap[Q; g] y).
Proof.
  transitivity (ιPr[Q; P; Y] (lmap[P; id[X]] x,rmap[Q; g] y)).
  - exact (prof_comp_dimap_inject Q P id[X] g Y x y).
  - apply func_proper. split; [| reflexivity].
    exact (prof_lmap_id P X Y x).
Defined.

End SingleActions.

(** ** Strength of a Specified Profunctor Composite

    Apply each input strength to a generating pair and reinsert at the
    context-extended intermediate object. Balance and the original coend
    mediator give descent. Only the supplied composition family is chosen;
    no tensor preservation, global coend choice or size order is assumed. *)

(** ** 指定 Profunctor 复合的强度

    对生成对的两个输入分别施加强度，并在扩展上下文后的中间对象处重新注入。
    平衡律及原 coend 中介给出下降。只选择给定复合族，不假定张量保持性、
    全局 coend 选择或大小次序。 *)

(** *** Balanced Context Extension

    Fix a monoidal category and two profunctors with chosen strengths.
    Select only the coends used below. The same value carrier/equality bounds remain
    independent. Extend the middle index with the original context functor. *)

(** *** 平衡的上下文扩展

    固定幺半范畴及两个带选定强度的 profunctor，只选择以下实际使用的 coend。
    原值载体与相等大小界保持独立，用原上下文函子扩展中间指标。 *)

Section CompositionStrength.
Local Open Scope monoidal_scope.
Local Open Scope ob_scope.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (Q P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context `{SQ : !HasProfStrength (MC := MC) Q} `{SP : !HasProfStrength (MC := MC) P}.

(** *** Two Fixed Boundary Coends

    Context extension needs only the target coend for balanced legs, then
    the source coend for descent. A full boundary family is used only later
    to package naturality and the complete strength. *)

(** *** 两个固定边界 coend

    平衡腿只需上下文扩展后的目标 coend；下降再需要来源 coend。
    完整边界族只在随后打包自然性及完整强度时使用。 *)

Section FixedBoundaries.
Context (Z X Y : C).
Context `{HT : !HasCoend SetCat (ProfCompKernel Q P (Z ⊗ X) (Z ⊗ Y))}.

(** A generating pair receives the same context in both factors. *)

(** 生成对的两个因子接受同一上下文。 *)

Program Definition ProfCompStrengthLeg (B : C)
  : (P (X,B) ×S Q (B,Y)) →r coend[ProfCompKernel Q P (Z ⊗ X) (Z ⊗ Y)]
  := MakeFunS_resp
    {|resp_func xy := ιPr[Q; P; Z ⊗ B]
        ((prof_strength (S := SP) Z) (fst xy),(prof_strength (S := SQ) Z) (snd xy))
    |}.
Next Obligation.
  intros [x y] [x' y'] [Hx Hy]. apply func_proper. split;
    apply func_proper; assumption.
Defined.

(** Naturality of the two strengths moves the middle arrow to its
    context extension; original coend gluing then balances the legs. *)

(** 两个强度的自然性将中间箭头改为其上下文扩展；原 coend 粘合使各腿平衡。 *)

Lemma prof_comp_strength_gluing
    {B B' : C} (h : Hom B B') (x : P (X,B)) (y : Q (B',Y))
  : ProfCompStrengthLeg B (x,lmap[Q; h] y)
      ≈S ProfCompStrengthLeg B' (rmap[P; h] x,y).
Proof.
  change (ιPr[Q; P; Z ⊗ B]
    ((prof_strength (S := SP) Z) x,(prof_strength (S := SQ) Z) (lmap[Q; h] y)) ≈S
    ιPr[Q; P; Z ⊗ B']
      ((prof_strength (S := SP) Z) (rmap[P; h] x),(prof_strength (S := SQ) Z) y)).
  transitivity (ιPr[Q; P; Z ⊗ B]
    ((prof_strength (S := SP) Z) x,lmap[Q; Z ⊲ h] ((prof_strength (S := SQ) Z) y))).
  - apply func_proper. split; [reflexivity |].
    exact (prof_strength_lmap (S := SQ) Z h y).
  - transitivity (ιPr[Q; P; Z ⊗ B']
      (rmap[P; Z ⊲ h] ((prof_strength (S := SP) Z) x),(prof_strength (S := SQ) Z) y)).
    + apply prof_comp_gluing.
    + apply func_proper. split; [| reflexivity].
      symmetry. exact (prof_strength_rmap (S := SP) Z h x).
Defined.

(** Use the existing balanced-legs constructor, retaining the same legs. *)

(** 使用已有平衡腿构造子，保留同一组腿。 *)

Definition ProfCompStrengthCowedge
  : Cowedge (ProfCompKernel Q P X Y)
      coend[ProfCompKernel Q P (Z ⊗ X) (Z ⊗ Y)]
  := ProfCompCowedge Q P ProfCompStrengthLeg
      (λ B B' h x y, prof_comp_strength_gluing h x y).

Context `{HS : !HasCoend SetCat (ProfCompKernel Q P X Y)}.

(** The transparent original mediator extends context to the composite. *)

(** 透明的原中介为复合扩展上下文。 *)

Definition prof_comp_strength
  : coend[ProfCompKernel Q P X Y] →r
      coend[ProfCompKernel Q P (Z ⊗ X) (Z ⊗ Y)]
  := prof_comp_desc Q P ProfCompStrengthCowedge.

(** On every generator descent is simultaneous strength and reinsertion. *)

(** 在每个生成元上，下降就是同时施加强度并重新注入。 *)

Lemma prof_comp_strength_inject (B : C)
    (x : P (X,B)) (y : Q (B,Y))
  : prof_comp_strength (ιPr[Q; P; B] (x,y)) ≈S
      ιPr[Q; P; Z ⊗ B] ((prof_strength (S := SP) Z) x,(prof_strength (S := SQ) Z) y).
Proof.
  exact (prof_comp_desc_β Q P ProfCompStrengthCowedge B (x,y)).
Defined.

(** The generating equation characterizes the complete descended map,
    using the original coend extensionality rather than representative
    equality or proof-field equality. *)

(** 生成元方程通过原 coend 外延性刻画整个下降映射，不使用代表或证明字段的原生相等。 *)

Lemma prof_comp_strength_unique
    (f : coend[ProfCompKernel Q P X Y] →r
      coend[ProfCompKernel Q P (Z ⊗ X) (Z ⊗ Y)])
    (Hf : ∀ B (x : P (X,B)) (y : Q (B,Y)),
      f (ιPr[Q; P; B] (x,y)) ≈S
        ιPr[Q; P; Z ⊗ B] ((prof_strength (S := SP) Z) x,(prof_strength (S := SQ) Z) y))
  : f ≈f prof_comp_strength.
Proof.
  apply (@prof_comp_hom_ext C C C Q P X Y HS). intros B [x y].
  transitivity (ιPr[Q; P; Z ⊗ B]
    ((prof_strength (S := SP) Z) x,(prof_strength (S := SQ) Z) y)).
  - exact (Hf B x y).
  - symmetry. exact (prof_comp_strength_inject B x y).
Defined.

End FixedBoundaries.

Context `{HC : !HasProfComp C C C Q P}.

(** Endpoint naturality follows on generators from the single-sided
    naturality of each input, without additional composition choices. *)

(** 端点自然性在生成元上由各输入的单侧自然性得到，不增加复合选择。 *)

Lemma prof_comp_strength_natural (Z : C)
    {X X' Y Y' : C} (f : Hom X' X) (g : Hom Y Y')
  : (prof_comp_strength Z X' Y' ∘r dimap[Q ∘Pr P; f; g])
      ≈f (dimap[Q ∘Pr P; Z ⊲ f; Z ⊲ g] ∘r prof_comp_strength Z X Y).
Proof.
  apply (@prof_comp_hom_ext C C C Q P X Y
    (@hasProfCompCoend C C C Q P HC X Y)). intros B [x y].
  change (prof_comp_strength Z X' Y'
    (dimap[Q ∘Pr P; f; g] (ιPr[Q; P; B] (x,y)))
    ≈S dimap[Q ∘Pr P; Z ⊲ f; Z ⊲ g]
      (prof_comp_strength Z X Y (ιPr[Q; P; B] (x,y)))).
  transitivity (prof_comp_strength Z X' Y'
    (ιPr[Q; P; B] (lmap[P; f] x,rmap[Q; g] y))).
  - apply func_proper. apply prof_comp_dimap_inject.
  - rewrite prof_comp_strength_inject.
    transitivity (ιPr[Q; P; Z ⊗ B]
      (lmap[P; Z ⊲ f] ((prof_strength (S := SP) Z) x),
        rmap[Q; Z ⊲ g] ((prof_strength (S := SQ) Z) y))).
    + apply func_proper. split.
      * exact (prof_strength_lmap (S := SP) Z f x).
      * exact (prof_strength_rmap (S := SQ) Z g y).
    + symmetry. transitivity (dimap[Q ∘Pr P; Z ⊲ f; Z ⊲ g]
        (ιPr[Q; P; Z ⊗ B] ((prof_strength (S := SP) Z) x,(prof_strength (S := SQ) Z) y))).
      * apply func_proper. exact (prof_comp_strength_inject Z X Y B x y).
      * apply prof_comp_dimap_inject.
Defined.

(** Package the same components into the existing context reindexing. *)

(** 将同一组分量打包到已有上下文重索引。 *)

Program Definition ProfCompStrengthN (Z : C)
  : Q ∘Pr P ⇒ ProfContext (MC := MC) (Q ∘Pr P) Z
  := MakeNat
    {|nt XY := prof_comp_strength Z (fst XY) (snd XY)|}
    {|nat_naturality := _|}.
Next Obligation.
  exact (prof_comp_strength_natural Z (fst f) (snd f)).
Qed.

(** Context substitution may be noninvertible. Its middle component moves
    between the factors by the same coend gluing equation. *)

(** 上下文代入不必可逆，其中间分量通过同一 coend 粘合方程在因子间移动。 *)

Lemma prof_comp_strength_context {Z W : C} (h : Hom Z W)
    (X Y : C)
  : (lmap[Q ∘Pr P; h ⊗ id[X]] ∘r prof_comp_strength W X Y)
      ≈f (rmap[Q ∘Pr P; h ⊗ id[Y]] ∘r prof_comp_strength Z X Y).
Proof.
  apply (@prof_comp_hom_ext C C C Q P X Y
    (@hasProfCompCoend C C C Q P HC X Y)). intros B [x y].
  change (lmap[Q ∘Pr P; h ⊗ id[X]]
    (prof_comp_strength W X Y (ιPr[Q; P; B] (x,y)))
    ≈S rmap[Q ∘Pr P; h ⊗ id[Y]]
      (prof_comp_strength Z X Y (ιPr[Q; P; B] (x,y)))).
  rewrite !prof_comp_strength_inject.
  rewrite prof_comp_lmap_inject, prof_comp_rmap_inject.
  transitivity (ιPr[Q; P; W ⊗ B]
    (rmap[P; h ⊗ id[B]] ((prof_strength (S := SP) Z) x),(prof_strength (S := SQ) W) y)).
  - apply func_proper. split; [| reflexivity].
    exact (prof_strength_context (HasProfStrength := SP) h X B x).
  - transitivity (ιPr[Q; P; Z ⊗ B]
      ((prof_strength (S := SP) Z) x,lmap[Q; h ⊗ id[B]] ((prof_strength (S := SQ) W) y))).
    + symmetry. exact (prof_comp_gluing Q P (h ⊗ id[B])
        ((prof_strength (S := SP) Z) x) ((prof_strength (S := SQ) W) y)).
    + apply func_proper. split; [reflexivity |].
      exact (prof_strength_context (HasProfStrength := SQ) h B Y y).
Defined.

(** Remove the unit context in each factor; the middle unitor is glued
    between them. Only the original selected unit boundaries are used. *)

(** 在各因子中移去单位上下文，并将中间单位子在它们之间粘合；只使用原选定单位边界。 *)

Lemma prof_comp_strength_unit (X Y : C)
  : (rmap[Q ∘Pr P; λ[Y]] ∘r prof_comp_strength 𝐈 X Y) ≈f lmap[Q ∘Pr P; λ[X]].
Proof.
  apply (@prof_comp_hom_ext C C C Q P X Y
    (@hasProfCompCoend C C C Q P HC X Y)). intros B [x y].
  change (rmap[Q ∘Pr P; λ[Y]]
    (prof_comp_strength 𝐈 X Y (ιPr[Q; P; B] (x,y)))
    ≈S lmap[Q ∘Pr P; λ[X]] (ιPr[Q; P; B] (x,y))).
  rewrite prof_comp_strength_inject.
  rewrite prof_comp_lmap_inject, prof_comp_rmap_inject.
  transitivity (ιPr[Q; P; 𝐈 ⊗ B]
    ((prof_strength (S := SP) 𝐈) x,lmap[Q; λ[B]] y)).
  - apply func_proper. split; [reflexivity |].
    exact (prof_strength_unit (HasProfStrength := SQ) B Y y).
  - transitivity (ιPr[Q; P; B]
      (rmap[P; λ[B]] ((prof_strength (S := SP) 𝐈) x),y)).
    + exact (prof_comp_gluing Q P (λ[B]) ((prof_strength (S := SP) 𝐈) x) y).
    + apply func_proper. split; [| reflexivity].
      exact (prof_strength_unit (HasProfStrength := SP) X B x).
Defined.

(** Nested context extension uses the two original associativity laws.
    Gluing their middle associator retains the same outer boundaries. *)

(** 嵌套上下文扩展使用两个原结合律；粘合它们的中间结合子保留同一组外部边界。 *)

Lemma prof_comp_strength_assoc (Z W X Y : C)
  : (lmap[Q ∘Pr P; α[Z; W; X]] ∘r
      prof_comp_strength Z (W ⊗ X) (W ⊗ Y) ∘r
      prof_comp_strength W X Y)
      ≈f (rmap[Q ∘Pr P; α[Z; W; Y]] ∘r prof_comp_strength (Z ⊗ W) X Y).
Proof.
  apply (@prof_comp_hom_ext C C C Q P X Y
    (@hasProfCompCoend C C C Q P HC X Y)). intros B [x y].
  change (lmap[Q ∘Pr P; α[Z; W; X]]
    (prof_comp_strength Z (W ⊗ X) (W ⊗ Y)
      (prof_comp_strength W X Y (ιPr[Q; P; B] (x,y))))
    ≈S rmap[Q ∘Pr P; α[Z; W; Y]]
      (prof_comp_strength (Z ⊗ W) X Y (ιPr[Q; P; B] (x,y)))).
  rewrite !prof_comp_strength_inject.
  rewrite prof_comp_lmap_inject, prof_comp_rmap_inject.
  transitivity (ιPr[Q; P; Z ⊗ (W ⊗ B)]
    (rmap[P; α[Z; W; B]] ((prof_strength (S := SP) (Z ⊗ W)) x),
      (prof_strength (S := SQ) Z) ((prof_strength (S := SQ) W) y))).
  - apply func_proper. split; [| reflexivity].
    exact (prof_strength_assoc (HasProfStrength := SP) Z W X B x).
  - transitivity (ιPr[Q; P; (Z ⊗ W) ⊗ B]
      ((prof_strength (S := SP) (Z ⊗ W)) x,
        lmap[Q; α[Z; W; B]] ((prof_strength (S := SQ) Z) ((prof_strength (S := SQ) W) y)))).
    + symmetry. exact (prof_comp_gluing Q P (α[Z; W; B])
        ((prof_strength (S := SP) (Z ⊗ W)) x) ((prof_strength (S := SQ) Z) ((prof_strength (S := SQ) W) y))).
    + apply func_proper. split; [reflexivity |].
      exact (prof_strength_assoc (HasProfStrength := SQ) Z W B Y y).
Defined.

(** Explicitly enable the composite strength on the supplied composition.
    Infer the two input strengths from the local instances, or pass them
    by name to select particular witnesses. Importing the module registers
    no chosen strength or coend model. *)

(** 在给定复合上显式启用复合强度。两个输入强度可由局部实例推断，也可按名称
    指定所需见证。导入模块不注册选定强度或 coend 模型。 *)

Program Definition ProfCompStrength
  : HasProfStrength (MC := MC) (Q ∘Pr P)
  :=
  {|prof_strengthN Z := ProfCompStrengthN Z
  ; prof_strength_context Z W h X Y := prof_comp_strength_context h X Y
  ; prof_strength_unit X Y := prof_comp_strength_unit X Y
  ; prof_strength_assoc Z W X Y := prof_comp_strength_assoc Z W X Y
  |}.

End CompositionStrength.
