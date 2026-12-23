From Cats.Set Require Import Subset.
From Cats Require Export
  Cat.Profunctor.Core
  Cat.Monoidal.Monoidal.
From Cats Require Import Cat.Isomorphism.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Left-Context Profunctor Strength

    A strength carries the same ordinary left context across both ends of
    a profunctor value. Fixing that context gives a natural transformation
    into an existing reindexing. Varying the context requires dinaturality;
    unit and associator laws specify its coherence. Neither symmetry,
    cartesian structure nor coend existence is assumed. *)

(** * 左上下文 Profunctor 强度

    强度让同一通常左上下文穿过 profunctor 值的两端。固定上下文时，作用是
    到已有重索引的自然变换；改变上下文需要双自然性，单位及结合定律
    指定其相干性。不要求对称性、笛卡尔结构或 coend 存在。 *)

(** Extend both profunctor boundaries by the same selected left context.
    This is just the existing reindexing, with its value bounds explicit. *)

(** 用同一选定左上下文扩展 profunctor 两端；这只是值界显式的已有重索引。 *)

Definition ProfContext@{u p +} {C : Cat} `{MC : !HasMonoidal C}
    (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})) (Z : C)
  : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  := ProfReindex (@TensorAtLF C _ Z) (@TensorAtLF C _ Z) P.

(** ** Chosen Strength on a Supplied Profunctor

    Fix a named monoidal category and a setoid-valued profunctor on it.
    Keep carrier and equality levels independent. The existing left-context
    functor supplies both boundary actions, without another tensor choice. *)

(** ** 给定 Profunctor 上的选定强度

    固定具名幺半范畴及其上的广集值 profunctor，保持载体及相等层级独立。
    已有左上下文函子提供两端作用，不另选张量。 *)

Section Interface.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}.
Context (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).

Minks.Mixin HasProfStrength
  :=
  (** Naturality in input and output is stored once, as an ordinary
      transformation; the underlying profunctor is the supplied parameter. *)

  (** 输入及输出自然性只保存一次，作为通常自然变换；底层 profunctor 为给定参数。 *)

  { prof_strengthN (Z : C)
      : P ⇒ ProfContext (MC := MC) P Z

  (** Substitution in the ordinary context may be performed on either end.
      This is dinaturality, not an invertibility requirement on that map. *)

  (** 通常上下文代入可在任一端进行；这是双自然性，不要求该映射可逆。 *)

  ; prof_strength_context {Z W : C} (h : Hom Z W)
      (X Y : C)
      : (lmap[P; h ⊗ id[X]] ∘r prof_strengthN W (X,Y)) ≈f
          (rmap[P; h ⊗ id[Y]] ∘r prof_strengthN Z (X,Y))

  (** Remove the unit through the two specified left-unitor boundaries. *)

  (** 通过两端指定左单位子移去单位上下文。 *)

  ; prof_strength_unit (X Y : C)
      : (rmap[P; λ[Y]] ∘r prof_strengthN 𝐈 (X,Y)) ≈f
          lmap[P; λ[X]]

  (** Nested contexts agree after the supplied associator boundaries;
      this law does not identify endpoints by native object equality. *)

  (** 嵌套上下文经给定结合子边界后相等，不用原生对象相等识别两端。 *)

  ; prof_strength_assoc (Z W X Y : C)
      : (lmap[P; α[Z; W; X]] ∘r
          prof_strengthN Z (W ⊗ X,W ⊗ Y) ∘r
          prof_strengthN W (X,Y)) ≈f
          (rmap[P; α[Z; W; Y]] ∘r
            prof_strengthN (Z ⊗ W) (X,Y))
  }.

End Interface.

Arguments HasProfStrength {_ _} _.
Arguments prof_strengthN {_ _ _ _} _.
Arguments prof_strength_context {_ _ _ _} {_ _} _ _ _.
Arguments prof_strength_unit {_ _ _ _} _ _.
Arguments prof_strength_assoc {_ _ _ _} _ _ _ _.

(** The pointwise action retains the component's existing respectful map. *)

(** 逐点作用保留分量已有的尊重映射。 *)

Definition prof_strength {C : Cat} `{MC : !HasMonoidal C}
    {P : Fct ((C^op) ×C C) SetCat} `{S : !HasProfStrength (MC := MC) P}
    (Z : C) {X Y : C}
  : P (X,Y) →r P (Z ⊗ X,Z ⊗ Y)
  := prof_strengthN (HasProfStrength := S) Z (X,Y).

Notation "'pstrength[' P ';' Z ']'" := (prof_strength (P := P) Z)
  (at level 0, format "pstrength[ P ;  Z ]")
  : prof_scope.

(** Naturality in both profunctor arguments is inherited from the single
    stored transformation, with the same fixed-context functor on both ends. *)

(** 两个 profunctor 变元的自然性均继承自唯一存储的变换，两端使用同一固定上下文函子。 *)

Lemma prof_strength_natural {C : Cat} {MC : HasMonoidal C}
    {P : Fct ((C^op) ×C C) SetCat} `{S : !HasProfStrength (MC := MC) P}
    (Z : C) {X X' Y Y' : C} (f : Hom X' X) (g : Hom Y Y')
  : ((prof_strength (S := S) Z) ∘r dimap[P; f; g]) ≈f
      (dimap[P; Z ⊲ f; Z ⊲ g] ∘r (prof_strength (S := S) Z)).
Proof.
  exact (nat_naturality (prof_strengthN (HasProfStrength := S) Z)
    (X := (X,Y)) (Y := (X',Y')) (f,g)).
Defined.

(** Input naturality is the stored two-sided square with an identity
    output; remove the context functor's identity by specified equality. *)

(** 输入自然性是输出取恒等的已有双侧方块；用指定相等消去上下文函子的恒等。 *)

Lemma prof_strength_lmap {C : Cat} {MC : HasMonoidal C}
    {P : Fct ((C^op) ×C C) SetCat} `{S : !HasProfStrength (MC := MC) P}
    (Z : C) {X X' Y : C} (f : Hom X' X)
  : ((prof_strength (S := S) Z) ∘r (@prof_lmap C C P Y X X' f)) ≈f
      (lmap[P; Z ⊲ f] ∘r (prof_strength (S := S) Z)).
Proof.
  transitivity (dimap[P; Z ⊲ f; Z ⊲ id[Y]] ∘r (prof_strength (S := S) Z)).
  - exact (prof_strength_natural (S := S) Z f id[Y]).
  - intros v. apply prof_dimap_proper; [reflexivity |].
    exact (tensor_l_id Z Y).
Defined.

(** Output naturality is the other single-sided specialization, with no
    additional naturality witness stored in a strength. *)

(** 输出自然性是另一单侧特化；强度中不另存自然性见证。 *)

Lemma prof_strength_rmap {C : Cat} {MC : HasMonoidal C}
    {P : Fct ((C^op) ×C C) SetCat} `{S : !HasProfStrength (MC := MC) P}
    (Z : C) {X Y Y' : C} (g : Hom Y Y')
  : ((prof_strength (S := S) Z) ∘r (@prof_rmap C C P X Y Y' g)) ≈f
      (rmap[P; Z ⊲ g] ∘r (prof_strength (S := S) Z)).
Proof.
  transitivity (dimap[P; Z ⊲ id[X]; Z ⊲ g] ∘r (prof_strength (S := S) Z)).
  - exact (prof_strength_natural (S := S) Z id[X] g).
  - intros v. apply prof_dimap_proper; [| reflexivity].
    exact (tensor_l_id Z X).
Defined.

(** ** Strength-Preserving Natural Transformations

    A transformation of profunctors preserves strength when changing the
    value commutes with extending both ends by the same context. Keep the
    original transformation and Type-valued preservation witnesses. No
    coend, symmetry or bound on the base category's sizes is needed. *)

(** ** 保持强度的自然变换

    Profunctor 的变换保持强度，意即改变值与在两端扩展同一上下文交换。
    保留原自然变换及 Type 值保持性见证，不需要 coend、对称性或基范畴大小界。 *)

(** *** Preservation on Existing Data

    Fix a monoidal category and independent value carrier/equality bounds.
    The supplied strengths use that same monoidal structure. Preservation
    is stable under natural equality, identities, vertical composition and
    specified natural inverses. *)

(** *** 已有数据上的保持性

    固定幺半范畴及独立的值载体／相等大小界；给定强度使用同一幺半结构。
    保持性对自然相等、恒等、竖直复合及指定自然逆稳定。 *)

Section Preservation.
Universes u p.
Context {C : Cat} {MC : HasMonoidal C}.

(** Only the context square is new; endpoint naturality belongs to the
    original natural transformation and is not stored a second time. *)

(** 只增加上下文方块；端点自然性属于原自然变换，不重复存储。 *)

Definition is_prof_strength_hom
    {P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})}
    `{SP : !HasProfStrength (MC := MC) P} `{SQ : !HasProfStrength (MC := MC) Q} (α : P ⇒ Q)
  : Type
  := ∀ Z X Y : C,
      (α (Z ⊗ X,Z ⊗ Y) ∘r (prof_strength (S := SP) Z)) ≈f
        ((prof_strength (S := SQ) Z) ∘r α (X,Y)).

(** Changing a transformation by designated natural equality transports
    its preservation witnesses without identifying their records. *)

(** 按指定自然相等改变变换可运输保持性见证，不识别其记录。 *)

Global Instance prof_strength_hom_equiv
    {P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})}
    `{SP : !HasProfStrength (MC := MC) P} `{SQ : !HasProfStrength (MC := MC) Q}
  : Proper (NatEq ==> iffT) (is_prof_strength_hom (SP := SP) (SQ := SQ)).
Proof.
  intros α β E. split; intros H Z X Y v.
  - change (β (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) v) ≈S
      (prof_strength (S := SQ) Z) (β (X,Y) v)).
    transitivity (α (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) v)).
    + symmetry. apply E.
    + transitivity ((prof_strength (S := SQ) Z) (α (X,Y) v)).
      * exact (H Z X Y v).
      * apply func_proper. apply E.
  - change (α (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) v) ≈S
      (prof_strength (S := SQ) Z) (α (X,Y) v)).
    transitivity (β (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) v)).
    + apply E.
    + transitivity ((prof_strength (S := SQ) Z) (β (X,Y) v)).
      * exact (H Z X Y v).
      * apply func_proper. symmetry. apply E.
Defined.

(** The original identity transformation preserves each chosen strength. *)

(** 原恒等变换保持每个选定强度。 *)

Lemma prof_strength_hom_id
    {P : Fct ((C^op) ×C C) (SetCat@{u p _ _})}
    `{SP : !HasProfStrength (MC := MC) P}
  : is_prof_strength_hom (SP := SP) (SQ := SP) IdN.
Proof. intros Z X Y v. reflexivity. Defined.

(** The two supplied context squares compose pointwise; the underlying
    transformation is precisely the original vertical composite. *)

(** 两个给定上下文方块逐点复合，底层变换恰为原竖直复合。 *)

Lemma prof_strength_hom_comp
    {P Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})}
    `{SP : !HasProfStrength (MC := MC) P} `{SQ : !HasProfStrength (MC := MC) Q}
    `{SR : !HasProfStrength (MC := MC) R} (β : Q ⇒ R) (α : P ⇒ Q)
    (Hβ : is_prof_strength_hom (SP := SQ) (SQ := SR) β)
    (Hα : is_prof_strength_hom (SP := SP) (SQ := SQ) α)
  : is_prof_strength_hom (SP := SP) (SQ := SR) (β ∘Nv α).
Proof.
  intros Z X Y v.
  change (β (Z ⊗ X,Z ⊗ Y) (α (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) v))
    ≈S (prof_strength (S := SR) Z) (β (X,Y) (α (X,Y) v))).
  transitivity (β (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SQ) Z) (α (X,Y) v))).
  - apply func_proper. exact (Hα Z X Y v).
  - exact (Hβ Z X Y (α (X,Y) v)).
Defined.

(** Invert the same context square through its two specified component
    isomorphisms. The general inverse-square theorem supplies the proof. *)

(** 通过两个指定分量同构反转同一上下文方块，证明由一般逆方块定理提供。 *)

Lemma prof_strength_hom_inverse
    {P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})}
    `{SP : !HasProfStrength (MC := MC) P} `{SQ : !HasProfStrength (MC := MC) Q}
    (α : P ⇒ Q) (Hα : is_prof_strength_hom (SP := SP) (SQ := SQ) α) (I : α ⦂ P ≅N Q)
  : is_prof_strength_hom (SP := SQ) (SQ := SP) (α ^-1N I).
Proof.
  intros Z X Y.
  exact (@iso_square_inv SetCat _ _ _ _
    (α (X,Y); I (X,Y)) (α (Z ⊗ X,Z ⊗ Y); I (Z ⊗ X,Z ⊗ Y))
    ((prof_strength (S := SP) Z)) ((prof_strength (S := SQ) Z)) (Hα Z X Y)).
Defined.

End Preservation.

(** A strong profunctor owns its one underlying mixed-variance functor
    and its strength relative to the selected monoidal structure. [StrongProf C]
    takes that choice implicitly. Minks supplies
    [MakeStrongProf] and the unique native view [StrongProfToFct]. The
    [StrongProf_hasProfStrength] projection exposes this choice to
    instance search. Importing the module selects no strength for
    an arbitrary functor. *)

(** 强 profunctor 保存唯一底层混合变元函子，以及相对于选定幺半结构的强度。
    [StrongProf C] 隐式接收该结构。
    Minks 提供 [MakeStrongProf] 及唯一原生视图 [StrongProfToFct]。
    [StrongProf_hasProfStrength] 投影向实例搜索暴露同一存储选择。
    导入模块不为任意函子选取强度。 *)

Minks.Struct StrongProf@{u p +} (C : Cat) `{MC : !HasMonoidal C}
  over  strongProf : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  with  hasProfStrength : HasProfStrength [C, MC, strongProf].

Arguments MakeStrongProf {_ _} _ _.
Arguments StrongProfToFct {_ _} _.
Arguments StrongProf_hasProfStrength {_ _} _.

(** ** The Strong Profunctor Category

    Fix the ambient monoidal structure and value bounds. Subset hom-sets
    retain preservation evidence but compare only the underlying natural
    transformations. Identity, composition and specified inverses retain
    their original computational maps. *)

(** ** 强 Profunctor 范畴

    固定环境幺半结构及值大小界。子集 Hom 广集保留保持性见证，但只比较底层
    自然变换。恒等、复合及指定逆均保留其原可计算映射。 *)

Section Categories.
Context {C : Cat} (MC : HasMonoidal C).

(** Cut out strength-preserving transformations in the original Hom setoid. *)

(** 从原 Hom 广集中截取保持强度的变换。 *)

Definition StrongProfHomS (P Q : @StrongProf _ MC)
  : SetC
  := SubsetS (@HomSet (FctCat ((C^op) ×C C) SetCat) P Q)
      (is_prof_strength_hom
        (SP := StrongProf_hasProfStrength P)
        (SQ := StrongProf_hasProfStrength Q)).

(** Identity changes no value and keeps the original chosen strength. *)

(** 恒等不改变值，并保留原选定强度。 *)

Definition strong_prof_id (P : @StrongProf _ MC)
  : StrongProfHomS P P
  := (IdN; prof_strength_hom_id (SP := StrongProf_hasProfStrength P)).

(** Lift the original vertical composition, with its two preservation proofs. *)

(** 提升原竖直复合，并保留两项保持性证明。 *)

Definition strong_prof_comp {P Q R : @StrongProf _ MC}
    (β : StrongProfHomS Q R) (α : StrongProfHomS P Q)
  : StrongProfHomS P R
  := (β.1 ∘Nv α.1; prof_strength_hom_comp
      (SP := StrongProf_hasProfStrength P)
      (SQ := StrongProf_hasProfStrength Q)
      (SR := StrongProf_hasProfStrength R)
      β.1 α.1 β.2 α.2).

(** The category laws are the original natural-transformation laws in
    designated equality, without proof irrelevance for the subset witnesses. *)

(** 范畴律就是指定相等下的原自然变换定律，不对隶属见证使用证明无关性。 *)

Program Definition StrongProfCat
  : Cat
  := MakeCat (@StrongProf _ MC)
    {|CatHomSet := StrongProfHomS
    ; cat_id := strong_prof_id
    ; cat_comp _ _ _ := strong_prof_comp
    |}.
Next Obligation.
  intros [β Hβ] [β' Hβ'] Eβ [α Hα] [α' Hα'] Eα O.
  exact (comp_proper (β O) (β' O) (Eβ O) (α O) (α' O) (Eα O)).
Defined.
Next Obligation. intros O. exact (comp_id_r (f.1 O)). Defined.
Next Obligation. intros O. exact (comp_id_l (f.1 O)). Defined.
Next Obligation.
  intros O. exact (comp_assoc (f.1 O) (g.1 O) (h.1 O)).
Defined.

(** Forget only the strength and preservation witnesses, retaining the
    supplied underlying functor and transformation exactly. *)

(** 只忘却强度及保持性见证，完整保留给定底层函子和变换。 *)

Program Definition StrongProfForgetF
  : Fct StrongProfCat (ProfCat C C)
  := MakeFct
    {|fobj := StrongProfToFct
    ; fmap P Q α := α.1
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros α β E. exact E. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Faithfulness follows from inherited natural equality. *)

(** 忠实性来自继承的自然相等。 *)

Lemma strong_prof_forget_faithful
  : is_faithful StrongProfForgetF.
Proof. intros P Q α β E. exact E. Defined.

(** Lift a supplied natural isomorphism, with its same forward and inverse
    maps. Preservation of the inverse comes from the general square lemma. *)

(** 用同一正向和逆向映射提升给定自然同构，逆的保持性来自一般方块引理。 *)

Program Definition StrongProfIso (P Q : @StrongProf _ MC)
    (α : StrongProfHomS P Q) (I : α.1 ⦂ P ≅N Q)
  : P ≅[StrongProfCat] Q
  := (α; ((α.1 ^-1N I;
      prof_strength_hom_inverse
        (SP := StrongProf_hasProfStrength P)
        (SQ := StrongProf_hasProfStrength Q)
        α.1 α.2 I); _)).
Next Obligation.
  split; intros XY.
  - exact (fst (I XY).2).
  - exact (snd (I XY).2).
Defined.

End Categories.

Arguments StrongProfCat C {MC}.
Arguments StrongProfForgetF C {MC}.
Arguments strong_prof_forget_faithful C {MC}.
Arguments StrongProfHomS {C MC} _ _.
Arguments strong_prof_id {C MC} _.
Arguments strong_prof_comp {C MC P Q R} _ _.
Arguments StrongProfIso {C MC} _ _ _ _.
