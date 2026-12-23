From Cats Require Import
  Cat.Computational.Arrow.Commutative
  Cat.Computational.Freyd.
From Cats.Set.Computational Require Import Strength.
From Cats.Set.Category Require Import
  Core
  Terminal
  Product
  Monoid.
From Cats.Set Require Import
  Constant.

(** * Reader on Setoids

    Postcomposition of respectful maps reads one shared
    environment. Pure values ignore it, and binary combination
    uses it in both inputs. All structures are explicitly
    selected and all maps remain transparent. *)

(** * 广集上的 Reader

    保相等映射的后合成读取同一个环境。纯值忽略环境，二元组合将同一环境用于
    两个输入。所有结构均须显式选择，全部映射保持透明。 *)

Local Open Scope monoidal_scope.

(** Postcomposition reuses respectful-map composition and its existing
    laws. The environment's equality level remains separate; the ambient
    carrier may be strictly larger than its equality-witness universe. *)

(** 后合成复用保相等映射复合及其已有定律。环境的相等层级单独保留，所在广集的
    载体宇宙可严格大于相等见证宇宙。 *)

Program Definition ReaderF@{r e u p +} (R : SetC@{r e})
  : Fct (SetCat@{u p _ _}) (SetCat@{u p _ _})
  := MakeFct
    {|fobj X := R →S X
    ; fmap X Y f := MakeFunS_resp {|resp_func g := f ∘r g|}
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros g g' H. apply comp_resp_proper; [reflexivity | exact H].
Defined.
Next Obligation. intros f g H k r. exact (H (k r)). Defined.
Next Obligation. intros f. apply comp_resp_id_l. Defined.
Next Obligation. intros k. apply comp_resp_assoc. Defined.

(** A constant respectful function gives a pure reader value. *)

(** 常值保相等函数给出 Reader 纯值。 *)

Program Definition reader_pure@{r e u p +}
    (R : SetC@{r e}) (X : SetC@{u p})
  : X →r (R →S X)
  := MakeFunS_resp {|resp_func x := MakeFunS_resp {|resp_func _ := x|}|}.
Next Obligation. intros r r' H. reflexivity. Defined.
Next Obligation. intros x x' H r. exact H. Defined.

(** Pair the outputs of two readers in their common environment. *)

(** 将同一环境下两个 Reader 的输出配对。 *)

Program Definition reader_pair@{r e u p +}
    (R : SetC@{r e}) (X Y : SetC@{u p})
  : ((R →S X) ×S (R →S Y)) →r (R →S (X ×S Y))
  := MakeFunS_resp
    {|resp_func p := MakeFunS_resp {|resp_func r := (fst p r, snd p r)|}
    |}.
Next Obligation.
  intros r r' H. split; apply func_proper; exact H.
Defined.
Next Obligation.
  intros [f g] [f' g'] [H K] r. split; [exact (H r) | exact (K r)].
Defined.

(** Pointwise pairing is the reader's natural tensorator. *)

(** 逐点配对就是 Reader 的自然 tensorator。 *)

Program Definition ReaderTensorN@{r e u p +} (R : SetC@{r e})
  : (tensorF (C := SetCat@{u p _ _}) ∘F
      (ReaderF@{r e u p _ _ _ _} R ×F ReaderF R)) ⇒
      (ReaderF R ∘F tensorF (C := SetCat@{u p _ _}))
  := MakeNat {|nt p := reader_pair R (fst p) (snd p)|}
      {|nat_naturality := _|}.
Next Obligation.
  destruct X as [P Q], Y as [P' Q'], f as [f g].
  intros [a b] r. split; reflexivity.
Qed.

(** The reader lax structure uses the existing cartesian monoidal model. *)

(** Reader 的 lax 结构使用已有笛卡尔幺半模型。 *)

Program Definition ReaderLax@{r e u p +} (R : SetC@{r e})
  : LaxMonoidalFct (SetCat@{u p _ _}) (SetCat@{u p _ _})
  := MakeLaxMonoidalFct (ReaderF R)
    {|lax_unit := reader_pure R UnitS
    ; lax_tensorN := ReaderTensorN R
    |}.
Next Obligation.
  intros [[] f] r. reflexivity.
Defined.
Next Obligation.
  intros [f []] r. reflexivity.
Defined.
Next Obligation.
  intros [[f g] h] r. split; [reflexivity |].
  split; reflexivity.
Defined.

(** The pure readers form a natural transformation. *)

(** Reader 纯值组成自然变换。 *)

Program Definition ReaderPureN@{r e u p +} (R : SetC@{r e})
  : IdF ⇒ ReaderF@{r e u p _ _ _ _} R
  := MakeNat {|nt X := reader_pure R X|} {|nat_naturality := _|}.
Next Obligation. intros x r. reflexivity. Qed.

(** Explicitly choose the lawful reader Applicative [ReaderA]. Pin the
    ambient levels independently of the environment throughout its data. *)

(** 显式选择带定律的 Reader Applicative [ReaderA]，在全部数据中固定独立于
    环境的所在层级。 *)

Program Definition ReaderA@{r e u p +} (R : SetC@{r e})
  : Applicative (SetCat@{u p _ _})
  := ApplicativeOfLaxMonoidalFct (ReaderLax R)
    {|applicative_pure := ReaderPureN R
    |}.
Next Obligation. intros [] r. reflexivity. Defined.
Next Obligation. intros [x y] r. split; reflexivity. Defined.

(** ** Reading the Same Environment Twice *)

(** ** 两次读取同一环境 *)

(** Flatten a nested reader by using the same environment at both levels. *)

(** 用同一环境执行两层读取，压平嵌套的 Reader。 *)

Program Definition reader_join@{r e u p +}
    (R : SetC@{r e}) (X : SetC@{u p})
  : (R →S (R →S X)) →r (R →S X)
  := MakeFunS_resp {|resp_func k := MakeFunS_resp {|resp_func r := k r r|}|}.
Next Obligation.
  intros r r' H. transitivity (k r' r).
  - exact (@func_proper _ _ k r r' H r).
  - apply func_proper. exact H.
Qed.
Next Obligation. intros k k' H r. exact (H r r). Qed.

(** Diagonal evaluation commutes with maps on results. *)

(** 对角求值与结果上的映射交换。 *)

Program Definition ReaderJoinN@{r e u p +} (R : SetC@{r e})
  : (ReaderF@{r e u p _ _ _ _} R ∘F ReaderF R) ⇒ ReaderF R
  := MakeNat {|nt X := reader_join R X|} {|nat_naturality := _|}.
Next Obligation. intros k r. reflexivity. Qed.

(** Constant readers and diagonal evaluation form the reader monad. *)

(** 常值读取与对角求值构成 Reader Monad。 *)

Program Definition ReaderM@{r e u p +} (R : SetC@{r e})
  : Monad (SetCat@{u p _ _})
  := MakeMonad (ReaderF R)
    {|monad_unit := ReaderPureN R
    ; monad_mul := ReaderJoinN R
    ; isMonad :=
        {|monad_unit_l_component := _
        ; monad_unit_r_component := _
        ; monad_assoc_component := _
        |}
    |}.
Next Obligation. intros k r. reflexivity. Qed.
Next Obligation. intros k r. reflexivity. Qed.
Next Obligation. intros k r. reflexivity. Qed.

(** Equip the reader with the canonical strength on setoids. *)

(** 为 Reader 配备广集上的规范强度。 *)

Definition ReaderStrongM@{r e u p +} (R : SetC@{r e})
  : StrongMonad (SetCat@{u p _ _})
  := SetStrongM (ReaderM R).

(** Sequencing readers recovers the original pointwise pairing. *)

(** Reader 的顺序组合恢复原有的逐点配对。 *)

Lemma reader_monad_pair@{r e u p +} (R : SetC@{r e}) (X Y : SetC@{u p})
  : monad_pair (ReaderStrongM R) (X := X) (Y := Y)
    ≈ φ₂[ReaderA R; X; Y].
Proof. intros [f g] r. split; reflexivity. Qed.

(** Both orders read the same environment, independently of the results. *)

(** 两种次序都读取同一个环境，不依赖计算结果。 *)

Program Definition ReaderStrongM_IsCommMonad@{r e u p +} (R : SetC@{r e})
  : IsCommMonad (C := SetCat@{u p _ _}) (ReaderStrongM R)
  := {|monad_pair_comm := _|}.
Next Obligation. intros [f g] r. split; reflexivity. Qed.

(** The original pointwise Applicative satisfies
    the same exchange square. *)

(** 原有的逐点 Applicative 满足同一个交换方块。 *)

Program Definition ReaderA_IsCommApplicative@{r e u p +} (R : SetC@{r e})
  : IsCommApplicative (C := SetCat@{u p _ _}) (ReaderA R)
  := {|applicative_pair_comm := _|}.
Next Obligation. intros [f g] r. split; reflexivity. Qed.

(** Every Reader computation is central. Reading the environment
    distinguishes centrality from purity whenever two inputs differ. *)

(** 每个 Reader 计算都是中心态射。若有两个可区分的环境，读取环境即可区分
    中心性与纯性。 *)

Definition reader_central@{r e u p +} {R : SetC@{r e}}
    {X Y : SetC@{u p}}
    (f : Hom[FreydPremonoidal (KleisliArrow (ReaderStrongM R))] X Y)
  : is_central f
  := @tensor_arrow_central _ _
       (KleisliArrow_IsMagmoidal (ReaderStrongM R)
         (H := ReaderStrongM_IsCommMonad R)) _ _ f.

(** Fullness would represent the environment lookup by a constant. *)

(** 满性将迫使环境读取可由常值表示。 *)

Lemma reader_center_full_eq (R : SetC)
    (H : is_full (FreydCenterF (KleisliArrow (ReaderStrongM R))))
    (s t : R) : s ≈S t.
Proof.
  pose (read := (const[UnitS] id_resp : UnitS →r (R →S R))).
  destruct (H UnitS R (read; reader_central (R := R) read)) as [f E].
  transitivity (f tt).
  - symmetry. exact (E tt s).
  - exact (E tt t).
Qed.
