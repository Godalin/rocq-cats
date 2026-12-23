From Cats Require Export
  Cat.Profunctor.StrongCoherence.
From Cats Require Import
  Cat.Monoidal.Bifct
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * The Monoidal Category of Strong Profunctors

    Assemble the existing composition bifunctor and specified structural
    comparisons. Tensor order is ordinary composition: the left factor
    follows the right one. Coends are supplied only for strong pairs;
    neither a global model nor tensor preservation of coends is assumed. *)

(** * 强 Profunctor 的幺半范畴

    装配已有复合双函子及指定结构比较。张量次序为通常复合：左因子在右因子
    之后执行。只为强对象对给出 coend，不假设全局模型或张量保持 coend。 *)

(** ** The Pentagon in Tensor Order

    Fix a monoidal base and chosen composites for strong pairs. Reverse
    the accepted ordered-value pentagon through its five specified
    isomorphisms. Functorial images provide the two whiskered inverses.
    No Hom-unit bounds are needed for this step. *)

(** ** 张量次序中的五边形

    固定幺半基范畴及强对象对的选定复合。通过五个指定同构反转已验收的有序值
    五边形；函子像提供两个须化逆。此步不需要 Hom 单位的大小界。 *)

Section Associativity.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf _ MC, HasProfComp C C C Q P).

Let K : Cat := @StrongProfCat _ MC.
Let T : Fct (K ×C K) K := StrongProfCompF MC HC.
Let t Q P := @StrongProfComp C MC Q P (HC Q P).
Let a R Q P := @StrongProfAssociator C MC R Q P
  (HC Q P) (HC R Q) (HC R (t Q P)) (HC (t R Q) P).

(** General inverse-path coherence supplies exactly the tensor pentagon. *)

(** 一般逆路径相干性恰好提供张量五边形。 *)

Lemma strong_prof_monoidal_pentagon
  : is_tensor_pentagon T (StrongProfAssociatorFct MC HC).
Proof.
  intros S R Q P.
  exact (@iso_pentagon_inv K _ _ _ _ _
    (a S R (t Q P)) (a (t S R) Q P)
    (fmap (AtLF T S) (a R Q P).1;
      fct_is_iso (AtLF T S) (a R Q P).1 (a R Q P).2)
    (a S (t R Q) P)
    (fmap (AtRF T P) (a S R Q).1;
      fct_is_iso (AtRF T P) (a S R Q).1 (a S R Q).2)
    (@strong_prof_pentagon C MC S R Q P
      (HC Q P) (HC R Q) (HC S R)
      (HC R (t Q P)) (HC (t R Q) P) (HC S (t R Q)) (HC (t S R) Q)
      (HC S (t R (t Q P))) (HC (t S R) (t Q P))
      (HC S (t (t R Q) P)) (HC (t S (t R Q)) P) (HC (t (t S R) Q) P))).
Qed.

End Associativity.

(** ** Hom Units and Complete Assembly

    The Hom carrier and equality levels must independently fit the value
    bounds. Keep the same Hom unit, selected coends and stored strengths.
    Natural unitors and the accepted triangle then feed the general
    bifunctor-to-monoidal constructor; no action laws are reimplemented. *)

(** ** Hom 单位与完整装配

    Hom 载体及相等层级须独立容纳于值界。保留同一 Hom 单位、选定 coend 及
    存储强度。自然单位子和已验收三角形随后进入一般双函子到幺半构造器，
    不重新实现作用定律。 *)

Section Assembly.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).

Let K : Cat := @StrongProfCat _ MC.
Let T : Fct (K ×C K) K := StrongProfCompF MC HC.
Let I : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC
  := StrongHomProf MC.
Let t Q P := @StrongProfComp C MC Q P (HC Q P).

(** Left unit evaluation is natural in strength-preserving inputs. *)

(** 左单位求值关于保持强度的输入自然。 *)

Program Definition StrongProfLeftUnitorFctN
  : AtLF T I ⇒ IdF
  := MakeNat
    {|nt P := (@StrongProfLeftUnitor C MC P (HC I P)).1|}
    {|nat_naturality := _|}.
Next Obligation.
  exact (@prof_left_unitor_natural C C X Y f.1 (HC I X) (HC I Y)).
Qed.

(** Keep the original identity-insertion inverses as component data. *)

(** 保留原恒等插入逆作为分量数据。 *)

Definition StrongProfLeftUnitorFct
  : AtLF T I ≅N IdF.
Proof.
  exists StrongProfLeftUnitorFctN. intros P.
  exact (@StrongProfLeftUnitor C MC P (HC I P)).2.
Defined.

(** Right unit evaluation forms the corresponding natural family. *)

(** 右单位求值形成对应自然族。 *)

Program Definition StrongProfRightUnitorFctN
  : AtRF T I ⇒ IdF
  := MakeNat
    {|nt P := (@StrongProfRightUnitor C MC P (HC P I)).1|}
    {|nat_naturality := _|}.
Next Obligation.
  exact (@prof_right_unitor_natural C C X Y f.1 (HC X I) (HC Y I)).
Qed.

(** Its component inverses remain the original right identity insertions. *)

(** 其分量逆仍为原右恒等插入。 *)

Definition StrongProfRightUnitorFct
  : AtRF T I ≅N IdF.
Proof.
  exists StrongProfRightUnitorFctN. intros P.
  exact (@StrongProfRightUnitor C MC P (HC P I)).2.
Defined.

(** Moving the specified associator across the accepted strong triangle
    gives the triangle in ordinary tensor order. *)

(** 将指定结合子移过已验收的强三角形，得到通常张量次序的三角形。 *)

Lemma strong_prof_monoidal_triangle (Q P : K)
  : fmap (AtLF T Q) (StrongProfLeftUnitorFctN P) ∘
      StrongProfAssociatorFctN MC HC ((Q,I),P)
      ≈ fmap (AtRF T P) (StrongProfRightUnitorFctN Q).
Proof.
  pose (i := @StrongProfAssociator C MC Q I P
    (HC I P) (HC Q I) (HC Q (t I P)) (HC (t Q I) P)).
  symmetry.
  exact (fst (@iso_move_r K _ _ _ i
    (fmap (AtRF T P) (StrongProfRightUnitorFctN Q))
    (fmap (AtLF T Q) (StrongProfLeftUnitorFctN P)))
    (@strong_prof_triangle C MC Q P
      (HC I P) (HC Q I) (HC Q (t I P)) (HC (t Q I) P) (HC Q P))).
Qed.

(** Assemble the existing bifunctor and structural comparisons. The
    generated Minks hierarchy retains the same category and choices. *)

(** 装配已有双函子及结构比较。生成的 Minks 层级保留同一范畴及选择。 *)

Definition StrongProfMonoidal
  : HasMonoidal K
  := Bifct_HasMonoidal T I (StrongProfAssociatorFct MC HC)
      StrongProfLeftUnitorFct StrongProfRightUnitorFct
      (strong_prof_monoidal_pentagon MC HC) strong_prof_monoidal_triangle.

(** The derived tensor map agrees with the original strong composition
    map in the specified subset equality, without identifying witnesses. *)

(** 导出的张量映射在指定子集相等下等于原强复合映射，不识别见证。 *)

Lemma strong_prof_monoidal_map {Q Q' P P' : K}
    (β : StrongProfHomS (MC := MC) Q Q') (α : StrongProfHomS (MC := MC) P P')
  : @HomEq K _ _
      (tensor_map (IM := HasMonoidal_interchange StrongProfMonoidal) β α)
      (@StrongProfCompMap C MC Q Q' P P' (HC Q P) (HC Q' P') β α).
Proof. exact (@bifct_sequence K T Q Q' P P' β α). Qed.

(** Identity components compare the reconstructed tensor functor with
    the original bifunctor by naturality, rather than record equality. *)

(** 恒等分量通过自然性比较重建张量函子与原双函子，而非记录相等。 *)

Program Definition StrongProfTensorN
  : tensorF (IM := HasMonoidal_interchange StrongProfMonoidal) ⇒ T
  := MakeNat {|nt QP := id|} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [Q P], Y as [Q' P'], f as [β α].
  exact (strong_prof_monoidal_map β α).
Qed.

(** The comparison and its specified inverse are identity arrows on the
    same selected composite, so every stored coend remains unchanged. *)

(** 比较及其指定逆是同一选定复合上的恒等箭头，故每个存储 coend 均保持不变。 *)

Definition StrongProfTensorIso
  : tensorF (IM := HasMonoidal_interchange StrongProfMonoidal) ≅N T.
Proof. exists StrongProfTensorN. intros QP. exact (@iso_refl K (T QP)).2. Defined.

End Assembly.
