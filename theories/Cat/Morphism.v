From Cats Require Import
  Cat.Core
  Cat.Terminal.

(** * Morphisms *)

(** * 态射 *)

(** ** Monomorphisms

    An arrow [f : Hom Y Z] is monic when it can be cancelled on the left
    of a composite: [f ∘ x ≈ f ∘ y] implies [x ≈ y]. The test arrows
    [x] and [y] may start at any common object [X]. This describes
    distinguishability by arrows, without requiring elements of objects.

    Cancellation implies its contrapositive constructively. The converse does
    not follow in general without additional assumptions, so the two
    properties are kept distinct. Use the weakest sufficient assumption.

    Similar definitions are provided for epimorphisms. *)

(** ** 单态射

    若 [f : Hom Y Z] 可从复合的左侧消去，即 [f ∘ x ≈ f ∘ y] 推出 [x ≈ y]，
    则称 [f] 为单态射。测试箭头 [x]、[y] 可以从任意共同对象 [X] 出发。
    这个定义用箭头描述可区分性，不要求对象具有元素。

    消去性质构造性地推出其逆否形式；一般情况下，反方向需要额外假设，故两种性质
    分开并使用最弱的充分假设。满态射也有类似定义。 *)

Section Monomorphisms.

Context {C : Cat}.

Definition is_mono {Y Z : C} (f : Hom Y Z)
  := ∀ X, ∀ x y : Hom X Y, f ∘ x ≈ f ∘ y → x ≈ y.

(** Distinct parallel inputs remain distinct after postcomposition. *)

(** 后合成后，不同的平行输入仍然不同。 *)

Definition is_mono_contrapositive {Y Z : C} (f : Hom Y Z)
  := ∀ X, ∀ x y : Hom X Y, x ≉ y → f ∘ x ≉ f ∘ y.

(** Left cancellation implies preservation of inequality constructively. *)

(** 左消去构造性地推出保持不相等。 *)

Proposition mono_implies_contrapositive {Y Z : C} (f : Hom Y Z)
  : is_mono f → is_mono_contrapositive f.
Proof. firstorder. Qed.

(** An identity arrow is monic. *)

(** 恒等箭头是单态射。 *)

Proposition mono_id {X : C}
  : is_mono id[X].
Proof.
  intros Y x y H. rewrite !comp_id_l in H. exact H.
Qed.

(** A composite of monomorphisms is monic. *)

(** 单态射的复合仍为单态射。 *)

Proposition mono_comp {X Y Z : C} (f : Hom X Y) (g : Hom Y Z)
  : is_mono f → is_mono g → is_mono (g ∘ f).
Proof.
  intros Hf Hg W x y H. apply Hf. apply Hg.
  rewrite <- !comp_assoc. exact H.
Qed.

(** The contrapositive mono property is closed under composition. *)

(** 单态射的逆否性质在复合下封闭。 *)

Proposition mono_contrapositive_comp {X Y Z : C} (f : Hom X Y) (g : Hom Y Z)
  : is_mono_contrapositive f → is_mono_contrapositive g
    → is_mono_contrapositive (g ∘ f).
Proof.
  intros Hf Hg W x y H. rewrite !comp_assoc.
  apply Hg. apply Hf. exact H.
Qed.

(** If a composite is monic, its first-applied factor is monic. *)

(** 复合为单态射时，先作用的因子也是单态射。 *)

Proposition mono_cancel_l {X Y Z : C} (f : Hom X Y) (g : Hom Y Z)
  : is_mono (g ∘ f) → is_mono f.
Proof.
  intros Hgf W x y H. apply Hgf.
  rewrite !comp_assoc. apply comp_proper; [reflexivity | exact H].
Qed.

(** The contrapositive property also descends to the first factor. *)

(** 复合的逆否性质也传递给先作用的因子。 *)

Proposition mono_contrapositive_cancel_l {X Y Z : C}
    (f : Hom X Y) (g : Hom Y Z)
  : is_mono_contrapositive (g ∘ f) → is_mono_contrapositive f.
Proof.
  intros Hgf W x y H E. apply (Hgf W x y H).
  rewrite !comp_assoc. apply comp_proper; [reflexivity | exact E].
Qed.

(** Every invertible arrow is monic. Cancellation stays transparent so
    computational cone witnesses may use the supplied inverse laws. *)

(** 每条可逆箭头都是单态射。消去保持透明，使可计算的锥见证能使用给定互逆律。 *)

Proposition iso_mono {X Y : C} (f : Hom X Y)
  : is_iso f → is_mono f.
Proof.
  intros [fi [H1 _]] Z x y H.
  transitivity (id ∘ x); [symmetry; apply comp_id_l |].
  transitivity ((fi ∘ f) ∘ x).
  - apply comp_proper; [symmetry; exact H1 | reflexivity].
  - transitivity (fi ∘ (f ∘ x)); [apply comp_assoc |].
    transitivity (fi ∘ (f ∘ y)).
    + apply comp_proper; [reflexivity | exact H].
    + transitivity ((fi ∘ f) ∘ y); [symmetry; apply comp_assoc |].
      transitivity (id ∘ y).
      * apply comp_proper; [exact H1 | reflexivity].
      * apply comp_id_l.
Defined.

End Monomorphisms.

(** Cancellation on a fixed arrow. *)

(** 固定箭头上的消去律。 *)

Minks.Mixin IsMono {C : Cat} {X Y : C} (f : Hom X Y)
  :=
  { mor_mono : is_mono f
  }.

(** Bundle an arrow with its cancellation law. *)

(** 将箭头与其消去律打包。 *)

Minks.Struct Mono {C : Cat} (X Y : C)
  over monoMap : @Hom C X Y
  with  isMono as isMono : IsMono [C, X, Y, monoMap].

Arguments MakeMono {_ _ _} _ _.
Arguments MonoToHom {_ _ _} _.
Arguments isMono {_ _ _} _.
Arguments mor_mono {_ _ _ _} _.

Coercion isMono : Mono >-> IsMono.

Notation "X '↣' Y" := (Mono X Y)
  (at level 35, no associativity)
  : cat_scope.

(** ** Bundled Monomorphisms

    Work in [C] and compare monomorphisms by factorization. *)

(** ** 打包的单态射

    在 [C] 中通过分解比较单态射。 *)

Section BundledMonos.

Context {C : Cat}.

(** The identity arrow bundled as a monomorphism. *)

(** 将恒等箭头组合为单态射。 *)

Definition Mono_id {X : C} : X ↣ X
  := MakeMono id[X] {|mor_mono := mono_id|}.

(** Compose two bundled monomorphisms. *)

(** 复合两个组合单态射。 *)

Definition Mono_comp {X Y Z : C} (f : Y ↣ Z) (g : X ↣ Y) : X ↣ Z
  := MakeMono (f ∘ g)
    {|mor_mono := mono_comp g f (mor_mono g) (mor_mono f)|}.

(** An arrow from a terminal object is monic. *)

(** 从终对象出发的箭头为单态射。 *)

Program Definition Mono_term `{HT : !HasTerminal C} {X : C} (f : Hom 1 X)
  : 1 ↣ X
  := MakeMono f {|mor_mono := _|}.
Next Obligation.
  intros Y x y _. rewrite term_η, (term_η y). reflexivity.
Qed.

(** An arrow factors through another with a retained factorization witness. *)

(** 箭头经过另一条箭头分解，并保留分解见证。 *)

Definition is_factored_through {X Y Z : C} (g : Hom Y Z) (f : Hom X Z)
  := ∃ h, f ≈ g ∘ h.

(** Mutual factors of monic arrows are the two maps of an isomorphism
    between their domains. *)

(** 单态射之间的两个相互分解因子构成其定义域之间的同构。 *)

Proposition iso_by_factor {X Y Z : C} {f : X ↣ Z} {g : Y ↣ Z}
  : is_factored_through g f → is_factored_through f g → X ≅ Y.
Proof.
  intros a b. exists a.1, b.1. split.
  - apply (mor_mono f). rewrite <- comp_assoc, <- b.2, <- a.2, comp_id_r.
    reflexivity.
  - apply (mor_mono g). rewrite <- comp_assoc, <- a.2, <- b.2, comp_id_r.
    reflexivity.
Defined.

End BundledMonos.

Arguments is_factored_through {_ _ _ _} _ _ /.

(** ** Subobjects

    A subobject of [X] chooses a domain [A] and a monomorphism into [X].
    Its order retains the factorization arrow. *)

(** ** 子对象

    [X] 的子对象选取定义域 [A] 以及到 [X] 的单态射。其序关系保留分解箭头。 *)

(** Choose an inclusion with fixed domain and codomain. *)

(** 在固定的定义域和余域之间选取包含映射。 *)

Minks.Mixin HasInclusion {C : Cat} (X A : C)
  :=
  { sub_mono :> A ↣ X
  }.

(** The domain is the same object used by the chosen inclusion. *)

(** 子对象的定义域就是所选包含映射的定义域。 *)

Minks.Struct Sub {C : Cat} (X : C)
  over subObject : Cat_objects C
  with  hasInclusion as hasInclusion : HasInclusion [C, X, subObject].

Arguments MakeSub {_ _} _ _.
Arguments SubToCat_objects {_ _} _.
Arguments hasInclusion {_ _} _.
Arguments sub_mono {_ _ _} _.

Coercion hasInclusion : Sub >-> HasInclusion.

Notation "X '⊆' Z" := (X : Sub Z)
  (at level 50)
  : cat_scope.

(** The largest subobject is represented by the identity. *)

(** 最大子对象由恒等单态射表示。 *)

Definition id_Sub {C : Cat} {X : C} : Sub X
  := MakeSub X {|sub_mono := Mono_id|}.

(** A global point regarded as a subobject. *)

(** 将全局点视为子对象。 *)

Definition term_Sub {C : Cat} `{HT : !HasTerminal C} {X : C} (f : Hom 1 X)
  : Sub X
  := MakeSub 1 {|sub_mono := Mono_term f|}.

(** The subobject preorder is given by factorization. *)

(** 分解给出子对象的预序。 *)

Definition Sub_le {C : Cat} (Z : C) (i j : Sub Z)
  := is_factored_through j i.

Infix "≲Sub" := (Sub_le _)
  (at level 70, no associativity)
  : cat_scope.

Notation "i '≲Sub[' Z ']' j" := (Sub_le Z i j)
  (at level 70, no associativity, only parsing)
  : cat_scope.

(** Subobject equivalence means mutual factorization. *)

(** 子对象等价就是相互分解。 *)

Definition Sub_eq {C : Cat} (Z : C) (i j : Sub Z)
  := i ≲Sub j ∧ j ≲Sub i.

Infix "~Sub" := (Sub_eq _)
  (at level 70, no associativity)
  : cat_scope.

Notation "i '~Sub[' Z ']' j" := (Sub_eq Z i j)
  (at level 70, no associativity, only parsing)
  : cat_scope.

(** *** Factorization over a Fixed Object

    Fix [Z] in [C]. Keep the identity and composite factors transparent
    so that they compute as arrows of the subobject category. *)

(** *** 固定对象上的分解

    固定 [C] 的对象 [Z]。恒等与复合分解保持透明，使其可作为子对象范畴
    的箭头参与计算。 *)

Section SubobjectOrder.

Context {C : Cat} {Z : C}.

(** The identity arrow factors each inclusion through itself. *)

(** 恒等箭头使每个包含映射经过自身分解。 *)

Definition sub_factor_id (s : Sub Z) : s ≲Sub s.
Proof. exists id. symmetry. apply comp_id_r. Defined.

(** Compose retained factorizations by composing their arrows. *)

(** 通过复合箭头复合所保留的分解。 *)

Definition sub_factor_comp {r s t : Sub Z} (a : r ≲Sub s) (b : s ≲Sub t)
  : r ≲Sub t.
Proof.
  exists (b.1 ∘ a.1).
  rewrite <- comp_assoc, <- b.2. exact a.2.
Defined.

(** The preorder uses those same computational witnesses. *)

(** 预序直接使用上述可计算的见证。 *)

Global Instance Sub_le_PreOrder : PreOrder (Sub_le Z)
  :=
  {|PreOrder_Reflexive := sub_factor_id
  ; PreOrder_Transitive r s t := sub_factor_comp
  |}.

(** Mutual factorization is an equivalence relation. *)

(** 相互分解是等价关系。 *)

Global Instance Sub_eq_Equivalence : Equivalence (Sub_eq Z).
Proof.
  split.
  - intros i. split; reflexivity.
  - intros i j [a b]. split; assumption.
  - intros i j k [a b] [c d]. split; transitivity j; assumption.
Qed.

(** The factor between two subobjects is monic. *)

(** 两个子对象之间的分解映射为单态射。 *)

Proposition Sub_le_Mono {i j : Sub Z}
  : i ≲Sub j → ∃ k : Hom i j, is_mono k.
Proof.
  intros a. exists a.1. apply (mono_cancel_l a.1 j).
  intros W x y E. rewrite <- a.2 in E. exact (mor_mono i W x y E).
Defined.

(** Equivalent subobjects have isomorphic representing domains. *)

(** 等价子对象具有同构的表示定义域。 *)

Proposition iso_by_Sub_eq {i j : Sub Z}
  : i ~Sub j → i ≅ j.
Proof.
  intros H. exact (iso_by_factor (f := i) (g := j) (fst H) (snd H)).
Defined.

End SubobjectOrder.

(** ** Epimorphisms

    Cancellation and its contrapositive are distinguished as for
    monomorphisms. *)

(** ** 满态射

    与单态射一样，消去性质与其逆否形式分开。 *)

Section Epimorphisms.

Context {C : Cat}.

Definition is_epi {X Y : C} (f : Hom X Y)
  := ∀ Z, ∀ x y : Hom Y Z, x ∘ f ≈ y ∘ f → x ≈ y.

(** Distinct parallel outputs remain distinct after precomposition. *)

(** 预合成后，不同的平行输出仍然不同。 *)

Definition is_epi_contrapositive {X Y : C} (f : Hom X Y)
  := ∀ Z, ∀ x y : Hom Y Z, x ≉ y → x ∘ f ≉ y ∘ f.

(** Right cancellation implies its contrapositive constructively. *)

(** 右消去构造性地推出其逆否形式。 *)

Proposition epi_implies_contrapositive {X Y : C} (f : Hom X Y)
  : is_epi f → is_epi_contrapositive f.
Proof. firstorder. Qed.

End Epimorphisms.
