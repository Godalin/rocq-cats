From Cats Require Export
  Cat.ObjectEquality
  Cat.Induced.

(** * Functors Preserving Object Equality

    A functor acts on the specified equality witnesses of objects.
    Its arrow map must carry the corresponding comparison arrows to
    the comparisons in the target. *)

(** * 保持对象相等的函子

    函子作用于对象的指定相等见证。其态射映射须将相应的比较箭头送到
    目标范畴的比较箭头。 *)

Minks.Mixin IsEqF {C D : Cat}
    `{EC : !HasObEq C} `{ED : !HasObEq D} (F : Fct C D)
  :=
  { fobj_proper :: Proper (ObEq ==> ObEq) (fobj F)
  ; fmap_ob_eq {X Y : C} (p : X ≈₀ Y)
    : fmap F (ob_eq_hom p) ≈ ob_eq_hom (fobj_proper X Y p)
  }.

(** The two object relations are fixed independently of the functor. *)

(** 函子两侧的对象相等关系分别给定。 *)

Minks.Struct EqFct (C D : Cat)
    `{EC : !HasObEq C} `{ED : !HasObEq D}
  over eqFunctor : Fct C D
  with  isEqF as isEqF : IsEqF [C, D, EC, ED, eqFunctor].

Arguments MakeEqFct {_ _ _ _} _ _.
Arguments EqFctToFct {_ _ _ _} _.
Arguments isEqF {_ _ _ _} _.

(** ** Action on Objects and Arrows

    Fix a functor preserving the two chosen object equalities. Any
    witnesses between the image endpoints give the same transport. *)

(** ** 对对象和态射的作用

    固定保持两侧所选对象相等的函子。像端点之间的任意见证给出相同的运输。 *)

Section Preservation.
Context {C D : Cat}
  `{EC : !HasObEq C} `{ED : !HasObEq D}
  (F : Fct C D) `{HF : !IsEqF F}.

(** The object map is a respectful map between the object setoids. *)

(** 对象映射是两个对象广集之间的保相等映射。 *)

Program Definition fobj_resp
  : ObSet C →r ObSet D
  := MakeFunS_resp
    {|resp_func := F
    ; resp_proper := fobj_proper
    |}.

(** The comparison law extends to any parallel target witness. *)

(** 比较箭头的保持律对目标端的任意平行见证均成立。 *)

Lemma fmap_ob_eq_witness {X Y : C} (p : X ≈₀ Y) (q : F X ≈₀ F Y)
  : fmap F (ob_eq_hom p) ≈ ob_eq_hom q.
Proof.
  transitivity (ob_eq_hom (fobj_proper (F := F) X Y p)).
  - apply fmap_ob_eq.
  - apply ob_eq_hom_unique.
Qed.

(** Mapping an arrow commutes with changing both endpoints. *)

(** 映射态射与改变两个端点可交换。 *)

Lemma fmap_hom_transport {X X' Y Y' : C}
    (p : X ≈₀ X') (q : Y ≈₀ Y')
    (p' : F X ≈₀ F X') (q' : F Y ≈₀ F Y') (f : Hom X Y)
  : fmap F (f⟦p,q⟧₀) ≈ (fmap F f)⟦p',q'⟧₀.
Proof.
  unfold hom_transport. rewrite !fmap_comp.
  apply comp_proper.
  - apply fmap_ob_eq_witness.
  - apply comp_proper; [reflexivity | apply fmap_ob_eq_witness].
Qed.

End Preservation.

(** The identity retains each object equality witness. *)

(** 恒等函子保留每个对象相等见证。 *)

Program Definition IdF_IsEqF (C : Cat) `{EC : !HasObEq C}
  : IsEqF (@IdF C)
  :=
  {|fobj_proper X Y p := p
  ; fmap_ob_eq := _
  |}.
Next Obligation. reflexivity. Qed.

Definition IdEqF (C : Cat) `{EC : !HasObEq C}
  : EqFct C C
  := MakeEqFct IdF (IdF_IsEqF C).

(** Composition uses the same comparison arrows in the middle category. *)

(** 复合在中间范畴使用同一套比较箭头。 *)

Program Definition CompF_IsEqF {C D E : Cat}
    `{EC : !HasObEq C} `{ED : !HasObEq D} `{EE : !HasObEq E}
    (G : Fct D E) (F : Fct C D) `{HG : !IsEqF G} `{HF : !IsEqF F}
  : IsEqF (G ∘F F)
  :=
  {|fobj_proper X Y p := fobj_proper (F := G) _ _ (fobj_proper X Y p)
  ; fmap_ob_eq := _
  |}.
Next Obligation.
  transitivity (fmap G (ob_eq_hom (fobj_proper X Y p))).
  - apply fmap_proper. apply fmap_ob_eq.
  - apply fmap_ob_eq.
Qed.

Definition CompEqF {C D E : Cat}
    `{EC : !HasObEq C} `{ED : !HasObEq D} `{EE : !HasObEq E}
    (G : EqFct D E) (F : EqFct C D)
  : EqFct C E
  := MakeEqFct (G ∘F F) (CompF_IsEqF G F).

(** ** Opposite Categories

    The opposite category keeps the object relation. Its comparison
    arrow uses the reversed equality in the original category. *)

(** ** 反范畴

    反范畴保留对象相等关系，比较箭头取原范畴中反向相等的作用。 *)

Section Opposite.
Context (C : Cat) `{EC : !HasObEq C}.

Program Definition op_HasObEq
  : HasObEq (C^op)
  :=
  {|ObEq := @ObEq C EC
  ; ob_eq_hom (X Y : C) p := ob_eq_hom (symmetry p)
  ; isObEq :=
    {|ObEq_Equivalence := ObEq_Equivalence (C := C)
    ; ob_eq_hom_id := _
    ; ob_eq_hom_comp := _
    |}
  |}.
Next Obligation. exact (ob_eq_hom_id (C := C) X (symmetry p)). Qed.
Next Obligation.
  exact (ob_eq_hom_comp (C := C) Z Y X (symmetry q) (symmetry p) (symmetry r)).
Qed.

Definition OpEqCat
  : EqCat
  := MakeEqCat (C^op) op_HasObEq.

End Opposite.

(** The opposite functor preserves these reversed comparisons. *)

(** 反函子保持这些反向比较箭头。 *)

Program Definition OpF_IsEqF {C D : Cat}
    `{EC : !HasObEq C} `{ED : !HasObEq D}
    (F : Fct C D) `{HF : !IsEqF F}
  : @IsEqF (OpEqCat C) (OpEqCat D) _ _ (F^opF)
  :=
  {|fobj_proper := fobj_proper (F := F)
  ; fmap_ob_eq := _
  |}.
Next Obligation.
  exact (fmap_ob_eq_witness F (symmetry p) _).
Qed.

Definition OpEqF {C D : Cat}
    `{EC : !HasObEq C} `{ED : !HasObEq D} (F : EqFct C D)
  : EqFct (OpEqCat C) (OpEqCat D)
  := MakeEqFct (F^opF) (OpF_IsEqF F).

(** ** Object Equality on an Induced Category

    For any functor out of a category with object equality, use the
    source relation on the indices and map its comparison arrows.
    The ambient target needs no object equality. *)

(** ** 诱导范畴的对象相等

    给定从带对象相等的范畴出发的函子，索引沿用来源的相等关系，比较箭头取
    来源比较箭头的像。环境目标范畴无需具有对象相等。 *)

Section Induced.
Context {C D : Cat} `{EC : !HasObEq C} (F : Fct C D).

Program Definition InducedCat_HasObEq
  : HasObEq (InducedCat C F)
  :=
  {|ObEq := @ObEq C EC
  ; ob_eq_hom (X Y : C) p := fmap F (ob_eq_hom p)
  ; isObEq :=
    {|ObEq_Equivalence := ObEq_Equivalence (C := C)
    ; ob_eq_hom_id := _
    ; ob_eq_hom_comp := _
    |}
  |}.
Next Obligation.
  rewrite ob_eq_hom_id. exact (fmap_id (IsFct := isFct F) (X := X)).
Qed.
Next Obligation.
  rewrite (ob_eq_hom_comp (C := C) X Y Z p q r).
  exact (fmap_comp (IsFct := isFct F) (ob_eq_hom q) (ob_eq_hom p)).
Qed.

Definition InducedEqCat
  : EqCat
  := MakeEqCat (InducedCat C F) InducedCat_HasObEq.

(** The first factor is identity on objects and on equality witnesses. *)

(** 分解的第一段在对象和相等见证上均为恒等。 *)

Program Definition InducedF_IsEqF
  : @IsEqF C InducedEqCat _ _ (InducedF F)
  :=
  {|fobj_proper X Y p := p
  ; fmap_ob_eq := _
  |}.
Next Obligation. reflexivity. Qed.

Definition InducedEqF
  : EqFct C InducedEqCat
  := MakeEqFct (InducedF F) InducedF_IsEqF.

(** If the original functor preserves object equality, so does the
    inclusion into its target. *)

(** 若原函子保持对象相等，则到目标范畴的嵌入也保持对象相等。 *)

Context `{ED : !HasObEq D} `{HF : !IsEqF F}.

Program Definition InducedInclusionF_IsEqF
  : @IsEqF InducedEqCat D _ _ (InducedInclusionF C F)
  :=
  {|fobj_proper := fobj_proper (F := F)
  ; fmap_ob_eq := _
  |}.
Next Obligation. exact (fmap_ob_eq (F := F) p). Qed.

Definition InducedInclusionEqF
  : EqFct InducedEqCat D
  := MakeEqFct (InducedInclusionF C F) InducedInclusionF_IsEqF.

End Induced.
