From Cats Require Export
  Cat.Computational.Arrow.Apply
  Cat.Computational.Arrow.Global
  Cat.Computational.Arrow.Commutative
  Cat.Monad.Extension
  Cat.Applicative.Morphism.
From Cats Require Import
  Cat.Isomorphism
  Cat.Induced
  Cat.Functor.FullyFaithful
  Cat.Adjunction
  Cat.Monad.Adjunction.
From Cats.Set.Category Require Import
  Core
  Terminal
  Product
  Cartesian.
From Cats.Set.Computational Require Import Arrow.
From Cats.Set.Category Require Import Hom.
From Cats.Set.Computational Require Import Strength.
From Cats.Set.Category Require Import Monoid.
From Cats.Set.Computational Require Import KleisliApply.
From Cats.Set Require Import
  Constant.

Import Cats.Cat.Core Cats.Cat.Product.Core.

Local Open Scope computation_scope.
Local Open Scope monad_scope.
Local Open Scope monoidal_scope.

(** Keep the standard monoidal structure folded during proof search.
    The operations remain transparent for clients of this module. *)

(** 证明搜索时保持标准幺半结构不展开；本模块的客户端仍可归约这些运算。 *)

Local Opaque CartCat_HasMonoidal.

(** * Naming Input-Indexed Computations

    Fix a cartesian Arrow over setoids, with the native computation hom
    carrier/equality levels matched to the base. Name a computation by
    its pure-input substitutions. Only this naming direction and its
    naturality require an ordinary Arrow, not dynamic application. *)

(** * 命名按输入索引的计算

    固定广集上的笛卡尔 Arrow，将原生计算 Hom 载体／相等层级对应到基底。
    以纯输入代入命名计算；命名方向及其自然性仅要求通常 Arrow，不要求
    动态应用。 *)

Section Naming.
Universes o u p.
Context {K : Cat@{o u p _ _}} (A : Arrow (SetCat@{u p _ _}) K).

(** Substitute each ordinary input purely into the computation. *)

(** 将每个通常输入纯地代入计算。 *)

Program Definition arrow_dynamic_name {X Y : SetC@{u p}}
    (f : Hom (A X) (A Y))
  : X →r ArrowGlobalF A Y
  := MakeFunS_resp {|resp_func x := f ∘ arr[A; const[UnitS] x]|}.
Next Obligation.
  intros x x' H. apply comp_proper; [reflexivity |].
  apply fmap_proper. intros z. exact H.
Qed.

(** Naming respects native computation equality. *)

(** 命名保持原生计算相等。 *)

Global Instance arrow_dynamic_name_proper {X Y : SetC@{u p}}
  : Proper (HomEq ==> ≈[X,ArrowGlobalF A Y])
      (@arrow_dynamic_name X Y).
Proof. intros f g H x. cbn. rewrite H. reflexivity. Qed.

(** Pure input substitution is ordinary precomposition of the name. *)

(** 纯输入代入就是命名的通常预合成。 *)

Lemma arrow_dynamic_name_pre {X X' Y : SetC@{u p}}
    (f : Hom (A X) (A Y)) (h : X' →r X)
  : arrow_dynamic_name (f ∘ arr[A; h])
    ≈f (arrow_dynamic_name f ∘r h).
Proof.
  intros x.
  change ((f ∘ arr[A; h]) ∘ arr[A; const[UnitS] x]
    ≈ f ∘ arr[A; const[UnitS] (h x)]).
  rewrite comp_assoc, <- fmap_comp.
  apply comp_proper; [reflexivity |].
  apply fmap_proper. intros []. reflexivity.
Qed.

(** An arbitrary following computation postcomposes every named value. *)

(** 任意后续计算后合成每个命名值。 *)

Lemma arrow_dynamic_name_post {X Y Z : SetC@{u p}}
    (f : Hom (A X) (A Y)) (k : Hom (A Y) (A Z))
  : arrow_dynamic_name (k ∘ f)
    ≈f (k _* ∘r arrow_dynamic_name f).
Proof. intros x. apply comp_assoc. Qed.

(** Package naming as a native Hom-setoid map.
    Its two setoids may have different native sizes;
    no common-bound identification is imposed. *)

(** 将命名打包为原生 Hom 广集映射；
    两侧广集可以具有不同原生大小，不施加共同界的同一化。 *)

Program Definition arrow_dynamic_name_resp (X Y : SetC@{u p})
  : HomSet (A X) (A Y) →r (X →S ArrowGlobalF A Y)
  := MakeFunS_resp {|resp_func := arrow_dynamic_name|}.

(** Naming a terminal-input computation and evaluating its name at the
    singleton leaves that computation unchanged. Only an ordinary Arrow
    and the uniqueness of the terminal input are used. *)

(** 命名终输入计算后，在单元素处求值命名，保持原计算不变。
    只使用通常 Arrow 及终输入的唯一性。 *)

Lemma arrow_dynamic_name_global {Y : SetC@{u p}}
    (f : Hom (A UnitS) (A Y))
  : arrow_dynamic_name f tt ≈ f.
Proof.
  cbn [arrow_dynamic_name func].
  transitivity (f ∘ arr[A; id_resp]).
  - apply comp_proper; [reflexivity |].
    apply fmap_proper. intros []. exact tt.
  - rewrite arrow_arr_id, comp_id_r. reflexivity.
Qed.

(** Naming a computation with ordinary context pairs the fixed context
    with its named result. Invert the pure unit-context square; only an
    ordinary Arrow is needed, with no dynamic application or Monad. *)

(** 命名带通常上下文的计算，等于将固定上下文配到命名结果旁。
    对纯单位上下文方块取逆即可证明，仅要求通常 Arrow，
    不使用动态应用或 Monad。 *)

Lemma arrow_dynamic_name_context {X Y : SetC@{u p}} (Z : SetC@{u p})
    (f : Hom (A X) (A Y)) (z : Z) (x : X)
  : arrow_dynamic_name (context[A; Z; f]) (z, x)
    ≈ fmap (ArrowGlobalF A) ⟨const[Y] z, id⟩ (arrow_dynamic_name f x).
Proof.
  change (second[A; f; Z] ∘ arr[A; const[UnitS] (z, x)]
    ≈ arr[A; ⟨const[Y] z, id⟩] ∘ (f ∘ arr[A; const[UnitS] x])).
  pose proof (iso_square_inv
    (arr[A; (π2 : UnitS ×S X →r X)];
      fct_is_iso A _ (CartUnitorLIso.2 X))
    (arr[A; (π2 : UnitS ×S Y →r Y)];
      fct_is_iso A _ (CartUnitorLIso.2 Y))
    (second[A; f; UnitS]) f (arrow_context_unit A f)) as Hu.
  change (arr[A; (⟨!, id⟩ : Y →r UnitS ×S Y)] ∘ f
    ≈ second[A; f; UnitS] ∘ arr[A; (⟨!, id⟩ : X →r UnitS ×S X)]) in Hu.
  transitivity (arr[A; const[UnitS] z × id_resp]
    ∘ (second[A; f; UnitS] ∘ arr[A; (⟨!, id⟩ : X →r UnitS ×S X)])
    ∘ arr[A; const[UnitS] x]).
  - symmetry. rewrite <- !comp_assoc,
      (arrow_second_natural A f (const[UnitS] z)),
      !comp_assoc, <- !fmap_comp.
    apply comp_proper; [reflexivity |].
    apply fmap_proper. intros []. split; reflexivity.
  - rewrite <- Hu, <- !comp_assoc, <- fmap_comp, !comp_assoc.
    apply comp_proper; [| reflexivity]. apply fmap_proper.
    intros y. split; reflexivity.
Qed.

(** Commutativity of global computations gives
    exchange after substituting any ordinary input.
    This equation only compares names. *)

(** 全局计算的交换性给出代入任意普通输入后的交换方程。此处只比较命名。 *)

Lemma arrow_dynamic_name_fanout_comm
    `{H : !IsCommApplicative (ArrowA K A)}
    {W X Y : SetC@{u p}}
    (f : Hom (A W) (A X)) (g : Hom (A W) (A Y))
  : arrow_dynamic_name (arr[A; σₚ[X; Y]] ∘ (f &&&[A] g))
    ≈f arrow_dynamic_name (g &&&[A] f).
Proof.
  intro w.
  change ((arr[A; σₚ[X; Y]] ∘ (f &&&[A] g))
      ∘ arr[A; const[UnitS] w]
    ≈ (g &&&[A] f) ∘ arr[A; const[UnitS] w]).
  rewrite comp_assoc, (arrow_fanout_pre A f g (const[UnitS] w)),
    (arrow_fanout_pre A g f (const[UnitS] w)).
  exact (applicative_pair_comm X Y
    (arrow_dynamic_name f w, arrow_dynamic_name g w)).
Qed.

End Naming.

(** * Evaluating Dynamic Names

    Add ArrowApply on the same native setoid base. Apply
    the chosen terminal-input computation to the singleton input,
    and prove both reconstruction laws. Computation equality
    remains native Hom equality; no independent pointwise
    extensionality assumption is introduced. *)

(** * 求值动态命名

    在同样原生广集基底上增加 ArrowApply，
    将选出的终输入计算应用于单元素输入，并证明两个重建律。
    计算相等保留原生 Hom 相等，不附加独立逐点外延性假设。 *)

Section Evaluation.
Universes o u p.
Context {K : Cat@{o u p _ _}} (AA : ArrowApply K).

(** A following computation may run after pairing or inside the
    dynamically supplied arrow. *)

(** 后续计算可在配对后运行，也可位于动态提供的箭头内部。 *)

Lemma arrow_apply_pair_post {X Y Z : SetC@{u p}}
    (k : Hom (AA (X ×S Y)) (AA Z))
  : apply[AA; Y; Z] ∘ arr[AA;
      (k _* ∘r arrow_apply_pair AA X Y) × id_resp] ≈ k.
Proof.
  transitivity ((apply[AA; Y; Z] ∘ arr[AA; k _* × id_resp])
    ∘ arr[AA; arrow_apply_pair AA X Y × id_resp]).
  - rewrite comp_assoc, <- fmap_comp.
    apply comp_proper; [reflexivity |].
    apply fmap_proper. intros [x y]. split; reflexivity.
  - rewrite arrow_apply_post, comp_assoc,
      arrow_apply_pair_id, comp_id_r.
    reflexivity.
Qed.

(** Run the terminal-input computation selected by the ordinary input. *)

(** 运行由通常输入选出的终输入计算。 *)

Definition arrow_dynamic_eval {X Y : SetC@{u p}}
    (f : X →r ArrowGlobalF AA Y)
  : Hom (AA X) (AA Y)
  := apply[AA; UnitS; Y] ∘ arr[AA; ⟨f, !⟩].

(** Evaluation respects pointwise equality of respectful names. *)

(** 求值保持保相等命名的逐点相等。 *)

Global Instance arrow_dynamic_eval_proper {X Y : SetC@{u p}}
  : Proper (≈[X,ArrowGlobalF AA Y] ==> HomEq)
      (@arrow_dynamic_eval X Y).
Proof.
  intros f g H. unfold arrow_dynamic_eval.
  apply comp_proper; [reflexivity |].
  apply fmap_proper. intros x. split; [exact (H x) | exact tt].
Qed.

(** Evaluating the name reconstructs the original computation. *)

(** 求值命名重建原计算。 *)

Lemma arrow_dynamic_eval_name {X Y : SetC@{u p}}
    (f : Hom (AA X) (AA Y))
  : arrow_dynamic_eval (arrow_dynamic_name AA f) ≈ f.
Proof.
  pose (j := (⟨id, !⟩ : X →r (X ×S UnitS))).
  pose (q := (π1 : (X ×S UnitS) →r X)).
  pose (k := f ∘ arr[AA; q]).
  transitivity ((apply[AA; UnitS; Y]
    ∘ arr[AA; (k _* ∘r arrow_apply_pair AA X UnitS) × id_resp])
    ∘ arr[AA; j]).
  - unfold arrow_dynamic_eval.
    rewrite comp_assoc, <- fmap_comp.
    apply comp_proper; [reflexivity |].
    apply fmap_proper. intros x. split.
    + change (f ∘ arr[AA; const[UnitS] x]
        ≈ (f ∘ arr[AA; q]) ∘ arr[AA; ⟨const[UnitS] x, id⟩]).
      rewrite comp_assoc, <- fmap_comp.
      apply comp_proper; [reflexivity |].
      apply fmap_proper. intros []. reflexivity.
    + exact tt.
  - rewrite arrow_apply_pair_post. unfold k.
    rewrite comp_assoc, <- fmap_comp.
    transitivity (f ∘ arr[AA; id_resp]).
    + apply comp_proper; [reflexivity |]. apply fmap_proper.
      intros x. reflexivity.
    + transitivity (f ∘ id).
      * apply comp_proper; [reflexivity |].
        exact (fmap_id (IsFct := isFct AA) (X := X)).
      * apply comp_id_r.
Qed.

(** Naming the evaluated computation returns the supplied name pointwise. *)

(** 命名求值后的计算，逐点返回所给命名。 *)

Lemma arrow_dynamic_name_eval {X Y : SetC@{u p}}
    (f : X →r ArrowGlobalF AA Y)
  : arrow_dynamic_name AA (arrow_dynamic_eval f) ≈f f.
Proof.
  intros x.
  unfold arrow_dynamic_name, arrow_dynamic_eval.
  cbn [func resp_func FunS_resp_hasResp].
  rewrite comp_assoc, <- fmap_comp.
  transitivity (arrow_apply_const AA (f x)).
  - unfold arrow_apply_const. apply comp_proper; [reflexivity |].
    apply fmap_proper. intros []. split; [reflexivity | exact tt].
  - apply arrow_apply_const_value.
Qed.

(** Package evaluation as the reverse native Hom-setoid map. All
    computational operations remain transparent. *)

(** 将求值打包为反向原生 Hom 广集映射；全部计算运算保持透明。 *)

Program Definition arrow_dynamic_eval_resp (X Y : SetC@{u p})
  : (X →S ArrowGlobalF AA Y) →r HomSet (AA X) (AA Y)
  := MakeFunS_resp {|resp_func := arrow_dynamic_eval|}.

(** For dynamic arrows, equality of names
    detects equality of computations. *)

(** 对动态箭头，命名相等可检测计算相等。 *)

Lemma arrow_dynamic_name_reflects {X Y : SetC@{u p}}
    (f g : Hom (AA X) (AA Y))
    (H : arrow_dynamic_name AA f ≈f arrow_dynamic_name AA g)
  : f ≈ g.
Proof.
  rewrite <- (arrow_dynamic_eval_name f),
    <- (arrow_dynamic_eval_name g).
  apply arrow_dynamic_eval_proper. exact H.
Qed.

(** Dynamic evaluation recovers each original
    computation from its name. Thus exchange on global
    computations suffices for full interchange. *)

(** 动态求值从命名恢复每个原计算。因此全局计算的交换性足以推出完整的
    张量交换律。 *)

Definition ArrowApply_IsMagmoidal
    `{H : !IsCommApplicative (ArrowA K AA)}
  : @IsMagmoidal _ (ArrowHasBinoidal AA).
Proof.
  apply Arrow_IsMagmoidal. intros W X Y f g.
  apply arrow_dynamic_name_reflects.
  exact (arrow_dynamic_name_fanout_comm AA f g).
Qed.

End Evaluation.

(** * The Monad of a Dynamic Arrow

    Fix an ArrowApply on native setoids, with independent carrier and
    equality levels. Its pure inclusion into the indexed computation
    category is left adjoint to taking computations from the terminal
    input. Reuse the general adjunction-to-Monad construction; no closed
    structure or new proof of the three Monad laws is needed. *)

(** * 动态 Arrow 的 Monad

    固定原生广集上的 ArrowApply，载体与相等层级保持独立。
    纯计算到索引计算范畴的包含左伴随于取终端输入的计算。
    复用一般伴随到 Monad 的构造，不需要闭结构，
    也不重新证明三条 Monad 定律。 *)

Section Theory.
Universes o u p.
Context {K : Cat@{o u p _ _}} (AA : ArrowApply K).

(** The dynamic Hom correspondence supplies the adjunction.
    The existing constructor handles size bounds
    without identifying native Hom levels. *)

(** 动态 Hom 对应给出伴随；已有构造处理大小界，不将原生 Hom 层级等同。 *)

Program Definition ArrowApplyAdj
  : InducedF AA ⊣ Hom((UnitS : ComputationCat AA),-)
  := AdjOfHom (InducedF AA) Hom((UnitS : ComputationCat AA),-)
      (arrow_dynamic_name_resp AA) (arrow_dynamic_eval_resp AA) _ _ _ _.
Next Obligation. exact (arrow_dynamic_eval_name AA f). Qed.
Next Obligation. exact (arrow_dynamic_name_eval AA g). Qed.
Next Obligation. exact (arrow_dynamic_name_pre AA f h). Qed.
Next Obligation. exact (arrow_dynamic_name_post AA f k). Qed.

(** Forward transposition names the supplied computation. *)

(** 正向转置命名所给计算。 *)

Lemma arrow_apply_adjunct {X Y : SetC@{u p}} (f : Hom (AA X) (AA Y))
  : f^♯[ArrowApplyAdj] ≈f arrow_dynamic_name AA f.
Proof. reflexivity. Qed.

(** Inverse transposition dynamically evaluates
    a value-indexed computation. *)

(** 逆转置动态求值由值索引的计算。 *)

Lemma arrow_apply_unadjunct {X Y : SetC@{u p}}
    (f : X →r ArrowGlobalF AA Y)
  : f^♭[ArrowApplyAdj] ≈ arrow_dynamic_eval AA f.
Proof. reflexivity. Qed.

(** The induced Monad stores exactly the global
    computations of the Arrow. *)

(** 诱导的 Monad 存储恰好该 Arrow 的全局计算。 *)

Definition ArrowMonad
  : Monad (SetCat@{u p _ _})
  := AdjMonad ArrowApplyAdj.

(** Identity components compare the underlying functor
    with [ArrowGlobalF], without requiring equality
    of functor structures or their law fields. *)

(** 恒等分量将底层函子与 [ArrowGlobalF] 比较，
    不要求函子结构或定律字段相等。 *)

Program Definition ArrowMonadUnderlyingIso
  : (ArrowMonad : Fct SetCat SetCat) ≅N ArrowGlobalF AA
  := (MakeNat {|nt X := id_resp|} {|nat_naturality := _|}; _).
Next Obligation. intros m. reflexivity. Qed.
Next Obligation.
  intros X. exists id_resp. split; intros m; reflexivity.
Defined.

(** The induced unit agrees with the existing pure global computation. *)

(** 诱导的单位与已有纯全局计算一致。 *)

Lemma arrow_monad_unit (X : SetC@{u p}) (x : X)
  : η[ArrowMonad] X x ≈ arrow_value_pure K AA X x.
Proof. exact (comp_id_l (arr[AA; const[UnitS] x])). Qed.

(** Multiplication runs the dynamically returned global computation. *)

(** 乘法运行动态返回的全局计算。 *)

Lemma arrow_monad_mul (X : SetC@{u p})
  : μ[ArrowMonad] X ≈f (arrow_dynamic_eval AA id_resp) _*.
Proof. reflexivity. Qed.

(** Extension first runs the input computation, then dynamically
    evaluates the continuation selected by its result. *)

(** 扩张先运行输入计算，再动态求值由其结果选定的续延。 *)

Lemma arrow_monad_extend {X Y : SetC@{u p}}
    (f : X →r ArrowGlobalF AA Y)
  : kleisli_extend ArrowMonad f ≈f (arrow_dynamic_eval AA f) _*.
Proof.
  intros m.
  change (arrow_dynamic_eval AA id_resp ∘ (arr[AA; f] ∘ m)
    ≈ arrow_dynamic_eval AA f ∘ m).
  rewrite <- comp_assoc. apply comp_proper; [| reflexivity].
  symmetry. exact (unadjunct_counit ArrowApplyAdj f).
Qed.

End Theory.

(** * Dynamic Arrow Reconstruction through Kleisli Computations

    Fix an ArrowApply on native setoids, keeping computation-object,
    Hom carrier and equality levels independent.
    Give its recovered Monad canonical setoid strength, reuse
    the general Kleisli comparison and its full-faithful inverse,
    and compare both composites with identity. Both directions
    preserve pure arrows, sequencing and ordinary context.
    The computation category is indexed by value objects; no
    representatives of other ambient objects are selected. *)

(** * 经 Kleisli 计算重建动态 Arrow

    固定原生广集上的 ArrowApply，保持计算对象、Hom 载体及相等层级独立。
    为回收 Monad 赋予规范广集强度，复用一般 Kleisli 比较及全忠实逆，并将
    两个复合与恒等函子比较。双向保持纯箭头、顺序组合及通常上下文。
    计算范畴按值对象索引，不选择其他环境对象的代表。 *)

Section Recovery.
Universes o u p.
Context {K : Cat@{o u p _ _}} (AA : ArrowApply K).

(** Give the recovered Monad canonical strength, retaining exactly
    [ArrowMonad] as its underlying Monad. *)

(** 为回收 Monad 赋予规范强度，底层恰好保留 [ArrowMonad]。 *)

Definition ArrowStrongM
  : StrongMonad (SetCat@{u p _ _})
  := SetStrongM (ArrowMonad AA).

(** Rebuild the Arrow using the existing strong-Monad construction. *)

(** 使用已有强 Monad 构造重建 Arrow。 *)

Definition ArrowKleisli
  : Arrow (SetCat@{u p _ _}) (KleisliCat (ArrowMonad AA))
  := KleisliArrow ArrowStrongM.

(** The general adjunction comparison evaluates dynamic names.
    Its object map is identity on value indices. *)

(** 一般伴随比较求值动态命名，在值索引上的对象映射为恒等。 *)

Definition DynamicEvaluationF
  : Fct (KleisliCat (ArrowMonad AA)) (ComputationCat AA)
  := AdjKleisliF (ArrowApplyAdj AA).

(** Reuse the general comparison theorem with computational transpose
    preimages; no native Hom sizes are identified. *)

(** 复用带可计算转置原像的一般比较定理，不等同原生 Hom 大小。 *)

Definition dynamic_evaluation_fully_faithful
  : is_fully_faithful DynamicEvaluationF
  := adj_kleisli_fully_faithful (ArrowApplyAdj AA).

(** Name original computations as reconstructed
    Kleisli arrows. Both functor laws are inherited
    from the general full-faithful inverse. *)

(** 将原计算命名为重建后的 Kleisli 箭头，两条函子律均继承自一般全忠实逆。 *)

Program Definition DynamicNamingF
  : Fct (ComputationCat AA) (KleisliCat (ArrowMonad AA))
  := let inverse := FullyFaithfulInverseF DynamicEvaluationF
       dynamic_evaluation_fully_faithful in
     MakeFct
       {|fobj X := X
       ; fmap X Y f := arrow_dynamic_name AA f
       ; isFct :=
           {|fmap_proper X Y := arrow_dynamic_name_proper AA
           ; fmap_id X := fmap_id (IsFct := isFct inverse) (X := X)
           ; fmap_comp X Y Z f g :=
               fmap_comp (IsFct := isFct inverse) (X := X) (Y := Y) (Z := Z) f g
           |}
       |}.

(** Evaluation after naming is naturally isomorphic
    to the original indexed computation category identity,
    with transparent identity maps. *)

(** 先命名再求值自然同构于原索引计算范畴的恒等，比较为透明恒等映射。 *)

Program Definition DynamicEvaluationNamingIso
  : (DynamicEvaluationF ∘F DynamicNamingF) ≅N (@IdF (ComputationCat AA))
  := (MakeNat {|nt X := id|} {|nat_naturality := _|}; _).
Next Obligation.
  change (id ∘ arrow_dynamic_eval AA (arrow_dynamic_name AA f)
    ≈ f ∘ id).
  rewrite comp_id_l, comp_id_r. exact (arrow_dynamic_eval_name AA f).
Qed.

Next Obligation.
  intros X. exists id. split; exact (comp_id_l id).
Defined.

(** Naming after evaluation is naturally isomorphic to the Kleisli
    identity. Identity components are the recovered Monad units. *)

(** 先求值再命名自然同构于 Kleisli 恒等，恒等分量是回收 Monad 的单位。 *)

Program Definition DynamicNamingEvaluationIso
  : (DynamicNamingF ∘F DynamicEvaluationF) ≅N
    (@IdF (KleisliCat (ArrowMonad AA)))
  := (MakeNat {|nt X := id|} {|nat_naturality := _|}; _).
Next Obligation.
  etransitivity.
  - exact (kleisli_comp_id_l (ArrowMonad AA)
      (arrow_dynamic_name AA (arrow_dynamic_eval AA f))).
  - transitivity f; [exact (arrow_dynamic_name_eval AA f) |].
    symmetry. exact (kleisli_comp_id_r (ArrowMonad AA) f).
Qed.

Next Obligation.
  intros X. exists id. split; exact (comp_id_l id).
Defined.

(** Naming sends an original pure arrow to reconstructed Monad return. *)

(** 命名将原纯箭头送到重建后的 Monad 返回。 *)

Lemma dynamic_naming_pure {X Y : SetC@{u p}} (f : X →r Y)
  : arrow_dynamic_name AA arr[AA; f] ≈f return[ArrowMonad AA; f].
Proof.
  intros x. transitivity (arrow_value_pure K AA Y (f x)).
  - change (arr[AA; f] ∘ arr[AA; const[UnitS] x]
      ≈ arr[AA; const[UnitS] (f x)]).
    rewrite <- fmap_comp. apply fmap_proper. intros []. reflexivity.
  - symmetry. exact (arrow_monad_unit AA Y (f x)).
Qed.

(** Naming preserves left ordinary context by the weaker ordinary-Arrow
    naming law and the canonical strength formula. *)

(** 由较弱的通常 Arrow 命名定律及规范强度公式，命名保持左侧通常上下文。 *)

Lemma dynamic_naming_context {X Y : SetC@{u p}} (Z : SetC@{u p})
    (f : Hom (AA X) (AA Y))
  : arrow_dynamic_name AA (context[AA; Z; f])
    ≈f context[ArrowKleisli; Z; arrow_dynamic_name AA f].
Proof.
  intros [z x]. exact (arrow_dynamic_name_context AA Z f z x).
Qed.

(** Naming preserves sequencing as Kleisli composition,
    with the original execution order. *)

(** 命名将顺序组合保持为 Kleisli 复合，保留原执行次序。 *)

Lemma dynamic_naming_comp {X Y Z : SetC@{u p}}
    (g : Hom (AA Y) (AA Z)) (f : Hom (AA X) (AA Y))
  : arrow_dynamic_name AA (g ∘ f)
    ≈f arrow_dynamic_name AA g
      ∘K[ArrowMonad AA] arrow_dynamic_name AA f.
Proof. exact (fmap_comp (obj := DynamicNamingF) g f). Qed.

(** Ordinary input substitution commutes with dynamic evaluation. *)

(** 通常输入代入与动态求值交换。 *)

Lemma dynamic_evaluation_pre {X Y Z : SetC@{u p}}
    (f : Y →r ArrowMonad AA Z) (h : X →r Y)
  : arrow_dynamic_eval AA (f ∘r h)
    ≈ arrow_dynamic_eval AA f ∘ arr[AA; h].
Proof. exact (unadjunct_comp_r (ArrowApplyAdj AA) f h). Qed.

(** Evaluation recovers the original pure
    arrow from reconstructed return. *)

(** 求值从重建后的返回恢复原纯箭头。 *)

Lemma dynamic_evaluation_pure {X Y : SetC@{u p}} (f : X →r Y)
  : arrow_dynamic_eval AA return[ArrowMonad AA; f] ≈ arr[AA; f].
Proof.
  transitivity (arrow_dynamic_eval AA
    (arrow_dynamic_name AA arr[AA; f])).
  - apply arrow_dynamic_eval_proper. symmetry.
    exact (dynamic_naming_pure f).
  - exact (arrow_dynamic_eval_name AA arr[AA; f]).
Qed.

(** Evaluation preserves Kleisli sequencing as original computation
    composition, reusing the comparison functor law. *)

(** 求值将 Kleisli 顺序组合保持为原计算复合，复用比较函子定律。 *)

Lemma dynamic_evaluation_comp {X Y Z : SetC@{u p}}
    (g : Y →r ArrowMonad AA Z) (f : X →r ArrowMonad AA Y)
  : arrow_dynamic_eval AA (g ∘K[ArrowMonad AA] f)
    ≈ arrow_dynamic_eval AA g ∘ arrow_dynamic_eval AA f.
Proof. exact (fmap_comp (obj := DynamicEvaluationF) g f). Qed.

(** The inverse comparison also preserves the original ordinary context
    action, by naming preservation and the two reconstruction laws. *)

(** 由命名保持性及两条重建律，逆向比较也保持原通常上下文作用。 *)

Lemma dynamic_evaluation_context {X Y : SetC@{u p}} (Z : SetC@{u p})
    (f : X →r ArrowMonad AA Y)
  : arrow_dynamic_eval AA (context[ArrowKleisli; Z; f])
    ≈ context[AA; Z; arrow_dynamic_eval AA f].
Proof.
  transitivity (arrow_dynamic_eval AA (arrow_dynamic_name AA
    (context[AA; Z; arrow_dynamic_eval AA f]))).
  - apply arrow_dynamic_eval_proper. symmetry.
    transitivity (context[ArrowKleisli; Z;
      arrow_dynamic_name AA (arrow_dynamic_eval AA f)]).
    + exact (dynamic_naming_context Z (arrow_dynamic_eval AA f)).
    + exact (arrow_context_proper (MC := SetCart_HasMonoidal)
        ArrowKleisli (HasArrow := Arrow_hasArrow ArrowKleisli) Z _ _
        (arrow_dynamic_name_eval AA f)).
  - exact (arrow_dynamic_eval_name AA _).
Qed.

End Recovery.

(** * Preservation of Dynamic Application

    Use a common native carrier/equality bound, as required
    for the reconstructed Kleisli Hom setoids to be input values. Reuse
    its existing ArrowApply model on the exact same strong Monad. The
    application comparisons reindex supplied computations through naming
    or evaluation; both equations use native computation equality. *)

(** * 动态应用的保持性

    使用共同原生载体／相等界，
    使重建后的 Kleisli Hom 广集能够作为输入值。
    在恰好同一个强 Monad 上复用已有 ArrowApply 模型。
    应用比较通过命名或求值重索引所给计算，
    两个方程均使用原生计算相等。 *)

Section Application.
Universes o u.
Context {K : Cat@{o u u _ _}} (AA : ArrowApply K).

(** Extend the same reconstructed Arrow by the existing Kleisli
    application model; no second strength or parent Arrow is stored. *)

(** 通过已有 Kleisli 应用模型扩充同一重建 Arrow，不另存强度或父 Arrow。 *)

Definition ArrowKleisliApply
  : ArrowApply (KleisliCat (ArrowMonad AA))
  := KleisliArrowApply (ArrowStrongM AA).

(** Naming preserves application after naming the supplied computation
    value. The ordinary input is retained. *)

(** 命名在命名所给计算值后保持应用，保留通常输入。 *)

Lemma dynamic_naming_apply (X Y : SetC@{u u})
  : arrow_dynamic_name AA apply[AA; X; Y]
    ≈f (apply[ArrowKleisliApply; X; Y]
      ∘r (arrow_dynamic_name_resp AA X Y × id_resp)).
Proof.
  intros [f x].
  change (apply[AA; X; Y] ∘ arr[AA; const[UnitS] (f, x)]
    ≈ f ∘ arr[AA; const[UnitS] x]).
  transitivity (arrow_apply_const AA f ∘ arr[AA; const[UnitS] x]).
  - unfold arrow_apply_const. rewrite comp_assoc, <- fmap_comp.
    apply comp_proper; [reflexivity |].
    apply fmap_proper. intros []. split; reflexivity.
  - rewrite arrow_apply_const_value. reflexivity.
Qed.

(** Evaluation preserves reconstructed application after evaluating the
    supplied computation value, using native Hom equality. *)

(** 求值在求值所给计算值后保持重建应用，使用原生 Hom 相等。 *)

Lemma dynamic_evaluation_apply (X Y : SetC@{u u})
  : arrow_dynamic_eval AA apply[ArrowKleisliApply; X; Y]
    ≈ apply[AA; X; Y]
      ∘ arr[AA; arrow_dynamic_eval_resp AA X Y × id_resp].
Proof.
  transitivity (arrow_dynamic_eval AA
    (arrow_dynamic_name AA apply[AA; X; Y]
      ∘r (arrow_dynamic_eval_resp AA X Y × id_resp))).
  - apply arrow_dynamic_eval_proper. intros [f x].
    change (f x
      ≈ arrow_dynamic_name AA apply[AA; X; Y]
        (arrow_dynamic_eval AA f, x)).
    symmetry.
    transitivity (arrow_dynamic_name AA (arrow_dynamic_eval AA f) x).
    + exact (dynamic_naming_apply X Y (arrow_dynamic_eval AA f, x)).
    + exact (arrow_dynamic_name_eval AA f x).
  - transitivity (arrow_dynamic_eval AA
        (arrow_dynamic_name AA apply[AA; X; Y])
      ∘ arr[AA; arrow_dynamic_eval_resp AA X Y × id_resp]).
    + exact (dynamic_evaluation_pre AA _ _).
    + apply comp_proper;
        [exact (arrow_dynamic_eval_name AA _) | reflexivity].
Qed.

End Application.

(** * Applicative Compatibility of Dynamic Reconstruction

    Fix a native-setoid ArrowApply with independent computation-object,
    Hom carrier and equality levels. Naming preserves the derived
    ordered operations by its already proved pure, composition
    and context laws. Its terminal-input specialization identifies
    the Monad-derived Applicative pairing with the original
    Arrow pairing. The existing underlying natural isomorphism
    preserves Applicative operations in both directions; no
    closed structure or common native size is needed. *)

(** * 动态重建的 Applicative 相容性

    固定原生广集上的 ArrowApply，保持计算对象、Hom 载体与相等层级独立。
    命名通过已有纯箭头、复合及上下文律保持导出的有序运算。其终输入特化将
    Monad 导出的 Applicative 配对与原 Arrow 配对相识别。已有底层自然同构
    双向保持 Applicative 运算，不需要闭结构或共同原生大小。 *)

Section Comparison.
Universes o u p.
Context {K : Cat@{o u p _ _}} (AA : ArrowApply K).

(** Naming preserves right context, since exchange is a pure arrow. *)

(** 交换为纯箭头，因此命名保持右上下文。 *)

Lemma dynamic_naming_first {X Y : SetC@{u p}} (Z : SetC@{u p})
    (f : Hom (AA X) (AA Y))
  : arrow_dynamic_name AA first[AA; f; Z]
    ≈f first[ArrowKleisli AA; arrow_dynamic_name AA f; Z].
Proof.
  unfold arrow_first, arrow_second.
  rewrite dynamic_naming_comp.
  apply (kleisli_comp_proper (ArrowMonad AA)).
  - etransitivity; [exact (dynamic_naming_comp AA _ _) |].
    apply (kleisli_comp_proper (ArrowMonad AA)).
    + exact (dynamic_naming_pure AA _).
    + exact (dynamic_naming_context AA Z f).
  - exact (dynamic_naming_pure AA _).
Qed.

(** Ordered splitting is preserved without exchanging its two effects. *)

(** 保持有序 split，不交换其中两个效应。 *)

Lemma dynamic_naming_split {X Y X' Y' : SetC@{u p}}
    (f : Hom (AA X) (AA Y)) (g : Hom (AA X') (AA Y'))
  : arrow_dynamic_name AA (f ***[AA] g)
    ≈f (arrow_dynamic_name AA f
      ***[ArrowKleisli AA] arrow_dynamic_name AA g).
Proof.
  unfold arrow_split, arrow_second.
  rewrite dynamic_naming_comp.
  apply (kleisli_comp_proper (ArrowMonad AA)).
  - exact (dynamic_naming_context AA Y g).
  - exact (dynamic_naming_first X' f).
Qed.

(** Pure copying and ordered splitting give the fanout comparison
    in every shared ordinary input, not only at terminal input. *)

(** 纯复制与有序 split 在每个共同通常输入处给出 fanout 比较，
    不限于终输入。 *)

Lemma dynamic_naming_fanout {W X Y : SetC@{u p}}
    (f : Hom (AA W) (AA X)) (g : Hom (AA W) (AA Y))
  : arrow_dynamic_name AA (f &&&[AA] g)
    ≈f (arrow_dynamic_name AA f
      &&&[ArrowKleisli AA] arrow_dynamic_name AA g).
Proof.
  unfold arrow_fanout.
  rewrite dynamic_naming_comp.
  apply (kleisli_comp_proper (ArrowMonad AA)).
  - exact (dynamic_naming_split f g).
  - exact (dynamic_naming_pure AA _).
Qed.

(** Both Applicatives have the same global-computation values. Reuse the
    identity-component comparison of the recovered Monad's functor. *)

(** 两个 Applicative 具有相同全局计算值；
    复用回收 Monad 函子的恒等分量比较。 *)

Definition DynamicApplicativeIso
  : MonadA (ArrowStrongM AA) ≅N ArrowA K AA
  := ArrowMonadUnderlyingIso AA.

(** Use the operation laws while leaving their computations abstract;
    transparency is restored before exposing clients. *)

(** 使用运算定律，同时保持其计算抽象；暴露客户端前恢复透明性。 *)

Local Opaque monad_pair arrow_fanout.

(** Pair abstract global computations before specializing to
    computations stored inside lifted products. Specialize the general
    Kleisli fanout comparison and cancel naming at terminal input. *)

(** 先配对抽象全局计算，再特化到存于提升积中的计算。
    特化一般 Kleisli fanout 比较，并消去终输入处的命名。 *)

Lemma dynamic_applicative_pair (X Y : SetC@{u p})
    (f : ArrowGlobalF AA X) (g : ArrowGlobalF AA Y)
  : φ₂[MonadA (ArrowStrongM AA); X; Y] (f, g)
    ≈S φ₂[ArrowA K AA; X; Y] (f, g).
Proof.
  symmetry.
  pose (nf := arrow_dynamic_name AA f).
  pose (ng := arrow_dynamic_name AA g).
  transitivity (arrow_dynamic_name AA (f &&&[AA] g) tt).
  - symmetry. exact (arrow_dynamic_name_global AA _).
  - transitivity ((nf &&&[ArrowKleisli AA] ng) tt).
    + exact (dynamic_naming_fanout f g tt).
    + transitivity (monad_pair (ArrowStrongM AA) (nf tt, ng tt)).
      * exact (kleisli_arrow_fanout (ArrowStrongM AA) nf ng tt).
      * apply func_proper. split.
        -- exact (arrow_dynamic_name_global AA f).
        -- exact (arrow_dynamic_name_global AA g).
Qed.

(** The direct and recovered routes preserve pure and ordered pairing,
    using the preceding abstract-value comparison. *)

(** 直接路径与回收路径通过前面的抽象值比较，保持纯值与有序配对。 *)

Lemma dynamic_applicative_hom
  : is_applicative_hom (MonadA (ArrowStrongM AA)) (ArrowA K AA)
      DynamicApplicativeIso.1.
Proof.
  split.
  - intros X x. exact (arrow_monad_unit AA X x).
  - intros X Y [f g]. exact (dynamic_applicative_pair X Y f g).
Qed.

(** The same chosen natural inverse preserves both
    operations by the general inverse theorem,
    without another calculation of Monad pairing. *)

(** 同一个选定自然逆由一般求逆定理保持两种运算，无需再次计算 Monad 配对。 *)

Lemma dynamic_applicative_inverse_hom
  : is_applicative_hom (ArrowA K AA) (MonadA (ArrowStrongM AA))
      (DynamicApplicativeIso.1 ^-1N DynamicApplicativeIso.2).
Proof.
  exact (applicative_hom_inverse _ _ _ dynamic_applicative_hom
    DynamicApplicativeIso.2).
Qed.

Local Transparent monad_pair arrow_fanout.

(** Commutativity passes between the original global computations and
    the strong monad recovered by the dynamic adjunction. *)

(** 交换性在原全局计算与动态伴随回收的强 Monad 之间双向传递。 *)

Lemma dynamic_applicative_comm
  : IsCommMonad (ArrowStrongM AA)
    ↔ IsCommApplicative (ArrowA K AA).
Proof.
  pose proof (applicative_iso_comm (MonadA (ArrowStrongM AA))
    (ArrowA K AA) DynamicApplicativeIso dynamic_applicative_hom) as E.
  split; intro H.
  - exact (fst E (MonadA_IsCommApplicative (ArrowStrongM AA))).
  - exact (MonadA_IsCommMonad (ArrowStrongM AA) (H := snd E H)).
Qed.

(** The recovered strong monad is commutative exactly when the original
    two context actions satisfy interchange. *)

(** 回收的强 Monad 可交换，当且仅当原有的两种上下文作用满足张量交换律。 *)

Lemma dynamic_interchange_iff
  : @IsMagmoidal _ (ArrowHasBinoidal AA)
    ↔ IsCommMonad (ArrowStrongM AA).
Proof.
  split; intro H.
  - exact (snd dynamic_applicative_comm
      (ArrowA_IsCommApplicative K AA)).
  - exact (ArrowApply_IsMagmoidal AA
      (H := fst dynamic_applicative_comm H)).
Qed.

End Comparison.

Local Transparent CartCat_HasMonoidal.
